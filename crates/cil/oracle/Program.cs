// Prints an assembly the way crates/cil/examples/cildump.rs does, but read with
// System.Reflection.Metadata. Used only to test fathom-cil.
//
//   dotnet run -- FILE
//   dotnet run -- --list LIST OUT

using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Text;

static class Program
{
    static int Main(string[] args)
    {
        if (args.Length == 3 && args[0] == "--list")
        {
            Directory.CreateDirectory(args[2]);
            var paths = File.ReadAllLines(args[1]);
            Parallel.For(0, paths.Length, index =>
                File.WriteAllText(Path.Combine(args[2], index + ".txt"), DumpPath(paths[index])));
            return 0;
        }
        if (args.Length == 1)
        {
            Console.Out.Write(DumpPath(args[0]));
            return 0;
        }
        Console.Error.WriteLine("usage: Oracle FILE | Oracle --list LIST OUT");
        return 2;
    }

    static string DumpPath(string path)
    {
        byte[] data;
        try { data = File.ReadAllBytes(path); } catch { return "unreadable\n"; }
        using var pe = new PEReader(ImmutableArray.Create(data));
        try { _ = pe.PEHeaders; } catch { return "notpe\n"; }
        if (pe.PEHeaders.CorHeader == null || pe.PEHeaders.PEHeader.CorHeaderTableDirectory.RelativeVirtualAddress == 0)
            return "notmanaged\n";
        var sb = new StringBuilder();
        MetadataReader reader;
        try { reader = pe.GetMetadataReader(MetadataReaderOptions.None); }
        catch { return "ERR\n"; }
        try { new Dumper(pe, reader, sb).Dump(); }
        catch (Exception e) { sb.Append("ERR ").Append(e.GetType().Name).Append('\n'); }
        return sb.ToString();
    }
}

sealed class Dumper(PEReader pe, MetadataReader r, StringBuilder o)
{
    static readonly SigProvider Sig = new();

    static string Tok(EntityHandle h) => h.IsNil ? "0" : "0x" + MetadataTokens.GetToken(h).ToString("x8");
    static string Tok(Handle h) => h.IsNil ? "0" : "0x" + MetadataTokens.GetToken(h).ToString("x8");
    static string Hex(int v) => "0x" + v.ToString("x");

    public static string Esc(string s)
    {
        var b = new StringBuilder();
        foreach (char c in s)
        {
            if (c >= 0x20 && c < 0x7f && c != '\\' && c != '"') b.Append(c);
            else b.Append("\\u").Append(((int)c).ToString("x4"));
        }
        return b.ToString();
    }

    string Str(StringHandle h) { try { return Esc(r.GetString(h)); } catch { return "ERR"; } }
    string Blob(BlobHandle h) { try { return Convert.ToHexString(r.GetBlobBytes(h)).ToLowerInvariant(); } catch { return "ERR"; } }
    string Guid(GuidHandle h)
    {
        if (h.IsNil) return "-";
        try { return Convert.ToHexString(r.GetGuid(h).ToByteArray()).ToLowerInvariant(); } catch { return "ERR"; }
    }
    static string RidList(IEnumerable<EntityHandle> handles) =>
        string.Join(",", handles.Select(h => MetadataTokens.GetRowNumber(h)));
    static string Try(Func<string> f) { try { return f(); } catch { return "ERR"; } }

    void Line(string s) => o.Append(s).Append('\n');

    public void Dump()
    {
        Line("version " + Esc(r.MetadataVersion));
        var t = new StringBuilder("tables");
        for (int i = 0; i < 64; i++)
        {
            var table = (TableIndex)i;
            if (i > 0x37 || (i > 0x2c && i < 0x30)) continue;
            int rows = r.GetTableRowCount(table);
            if (rows == 0) continue;
            t.Append(' ').Append(i.ToString("x2")).Append(':').Append(rows).Append(':')
             .Append(r.GetTableRowSize(table)).Append(':').Append(r.GetTableMetadataOffset(table));
        }
        Line(t.ToString());

        int Rows(TableIndex ti) => r.GetTableRowCount(ti);

        if (Rows(TableIndex.Module) > 0)
        {
            var m = r.GetModuleDefinition();
            Line($"module gen={m.Generation} name={Str(m.Name)} mvid={Guid(m.Mvid)} encid={Guid(m.GenerationId)} encbase={Guid(m.BaseGenerationId)}");
        }
        for (int i = 1; i <= Rows(TableIndex.TypeRef); i++)
        {
            var x = r.GetTypeReference(MetadataTokens.TypeReferenceHandle(i));
            Line($"typeref {i} scope={Tok(x.ResolutionScope)} name={Str(x.Name)} ns={Str(x.Namespace)}");
        }
        for (int i = 1; i <= Rows(TableIndex.TypeDef); i++)
        {
            var x = r.GetTypeDefinition(MetadataTokens.TypeDefinitionHandle(i));
            var layout = x.GetLayout();
            Line($"typedef {i} flags={Hex((int)x.Attributes)} name={Str(x.Name)} ns={Str(x.Namespace)} extends={Tok(x.BaseType)} decl={Tok(x.GetDeclaringType())} layout={layout.PackingSize},{layout.Size}"
                + $" fields={Try(() => RidList(x.GetFields().Select(h => (EntityHandle)h)))}"
                + $" methods={Try(() => RidList(x.GetMethods().Select(h => (EntityHandle)h)))}"
                + $" props={Try(() => RidList(x.GetProperties().Select(h => (EntityHandle)h)))}"
                + $" events={Try(() => RidList(x.GetEvents().Select(h => (EntityHandle)h)))}"
                + $" gps={Try(() => RidList(x.GetGenericParameters().Select(h => (EntityHandle)h)))}"
                + $" ifaces={Try(() => RidList(x.GetInterfaceImplementations().Select(h => (EntityHandle)h)))}"
                + $" mimpls={Try(() => RidList(x.GetMethodImplementations().Select(h => (EntityHandle)h)))}");
        }
        for (int i = 1; i <= Rows(TableIndex.Field); i++)
        {
            var x = r.GetFieldDefinition(MetadataTokens.FieldDefinitionHandle(i));
            string sig = Try(() => x.DecodeSignature(Sig, null));
            string marshal = x.GetMarshallingDescriptor().IsNil ? "-" : Blob(x.GetMarshallingDescriptor());
            Line($"field {i} owner={Tok(x.GetDeclaringType())} flags={Hex((int)x.Attributes)} name={Str(x.Name)} sig={sig} offset={x.GetOffset()} rva={x.GetRelativeVirtualAddress()} const={Tok(x.GetDefaultValue())} marshal={marshal}");
        }
        for (int i = 1; i <= Rows(TableIndex.MethodDef); i++)
        {
            var x = r.GetMethodDefinition(MetadataTokens.MethodDefinitionHandle(i));
            var import = x.GetImport();
            string imp = import.Name.IsNil && import.Module.IsNil ? "-" : $"{Hex((int)import.Attributes)},{Str(import.Name)},{Tok(import.Module)}";
            Line($"method {i} owner={Tok(x.GetDeclaringType())} rva={Hex(x.RelativeVirtualAddress)} impl={Hex((int)x.ImplAttributes)} flags={Hex((int)x.Attributes)} name={Str(x.Name)} sig={Try(() => SigProvider.Method(x.DecodeSignature(Sig, null)))}"
                + $" params={Try(() => RidList(x.GetParameters().Select(h => (EntityHandle)h)))} gps={Try(() => RidList(x.GetGenericParameters().Select(h => (EntityHandle)h)))} import={imp}");
            if (x.RelativeVirtualAddress != 0 && ((int)x.ImplAttributes & 3) == 0) Body(x.RelativeVirtualAddress);
        }
        for (int i = 1; i <= Rows(TableIndex.Param); i++)
        {
            var x = r.GetParameter(MetadataTokens.ParameterHandle(i));
            string marshal = x.GetMarshallingDescriptor().IsNil ? "-" : Blob(x.GetMarshallingDescriptor());
            Line($"param {i} flags={Hex((int)x.Attributes)} seq={x.SequenceNumber} name={Str(x.Name)} const={Tok(x.GetDefaultValue())} marshal={marshal}");
        }
        for (int i = 1; i <= Rows(TableIndex.InterfaceImpl); i++)
        {
            var x = r.GetInterfaceImplementation(MetadataTokens.InterfaceImplementationHandle(i));
            Line($"iface {i} type={Tok(x.Interface)}");
        }
        for (int i = 1; i <= Rows(TableIndex.MemberRef); i++)
        {
            var x = r.GetMemberReference(MetadataTokens.MemberReferenceHandle(i));
            string sig = Try(() => x.GetKind() == MemberReferenceKind.Method
                ? SigProvider.Method(x.DecodeMethodSignature(Sig, null))
                : "field " + x.DecodeFieldSignature(Sig, null));
            Line($"memberref {i} parent={Tok(x.Parent)} name={Str(x.Name)} sig={sig}");
        }
        for (int i = 1; i <= Rows(TableIndex.Constant); i++)
        {
            var x = r.GetConstant(MetadataTokens.ConstantHandle(i));
            Line($"const {i} type={(int)x.TypeCode} parent={Tok(x.Parent)} value={Blob(x.Value)}");
        }
        for (int i = 1; i <= Rows(TableIndex.CustomAttribute); i++)
        {
            var x = r.GetCustomAttribute(MetadataTokens.CustomAttributeHandle(i));
            Line($"attr {i} parent={Tok(x.Parent)} ctor={Tok(x.Constructor)} value={Blob(x.Value)}");
        }
        for (int i = 1; i <= Rows(TableIndex.DeclSecurity); i++)
        {
            var x = r.GetDeclarativeSecurityAttribute(MetadataTokens.DeclarativeSecurityAttributeHandle(i));
            Line($"security {i} action={(int)x.Action} parent={Tok(x.Parent)} value={Blob(x.PermissionSet)}");
        }
        for (int i = 1; i <= Rows(TableIndex.StandAloneSig); i++)
        {
            var x = r.GetStandaloneSignature(MetadataTokens.StandaloneSignatureHandle(i));
            string sig = Try(() => x.GetKind() == StandaloneSignatureKind.Method
                ? SigProvider.Method(x.DecodeMethodSignature(Sig, null))
                : "locals(" + string.Join(",", x.DecodeLocalSignature(Sig, null)) + ")");
            Line($"standalone {i} sig={sig}");
        }
        for (int i = 1; i <= Rows(TableIndex.Event); i++)
        {
            var x = r.GetEventDefinition(MetadataTokens.EventDefinitionHandle(i));
            var a = x.GetAccessors();
            Line($"event {i} flags={Hex((int)x.Attributes)} name={Str(x.Name)} type={Tok(x.Type)} add={Tok(a.Adder)} remove={Tok(a.Remover)} raise={Tok(a.Raiser)} other={RidList(a.Others.Select(h => (EntityHandle)h))}");
        }
        for (int i = 1; i <= Rows(TableIndex.Property); i++)
        {
            var x = r.GetPropertyDefinition(MetadataTokens.PropertyDefinitionHandle(i));
            var a = x.GetAccessors();
            Line($"property {i} flags={Hex((int)x.Attributes)} name={Str(x.Name)} sig={Try(() => SigProvider.Method(x.DecodeSignature(Sig, null)))} get={Tok(a.Getter)} set={Tok(a.Setter)} other={RidList(a.Others.Select(h => (EntityHandle)h))} const={Tok(x.GetDefaultValue())}");
        }
        for (int i = 1; i <= Rows(TableIndex.MethodImpl); i++)
        {
            var x = r.GetMethodImplementation(MetadataTokens.MethodImplementationHandle(i));
            Line($"methodimpl {i} type={Tok(x.Type)} body={Tok(x.MethodBody)} decl={Tok(x.MethodDeclaration)}");
        }
        for (int i = 1; i <= Rows(TableIndex.ModuleRef); i++)
            Line($"moduleref {i} name={Str(r.GetModuleReference(MetadataTokens.ModuleReferenceHandle(i)).Name)}");
        for (int i = 1; i <= Rows(TableIndex.TypeSpec); i++)
        {
            var x = r.GetTypeSpecification(MetadataTokens.TypeSpecificationHandle(i));
            Line($"typespec {i} sig={Try(() => x.DecodeSignature(Sig, null))}");
        }
        if (Rows(TableIndex.Assembly) > 0)
        {
            var x = r.GetAssemblyDefinition();
            var v = x.Version;
            Line($"assembly name={Str(x.Name)} ver={v.Major}.{v.Minor}.{v.Build}.{v.Revision} flags={Hex((int)x.Flags)} hash={Hex((int)x.HashAlgorithm)} key={Blob(x.PublicKey)} culture={Str(x.Culture)}");
        }
        for (int i = 1; i <= Rows(TableIndex.AssemblyRef); i++)
        {
            var x = r.GetAssemblyReference(MetadataTokens.AssemblyReferenceHandle(i));
            var v = x.Version;
            Line($"assemblyref {i} name={Str(x.Name)} ver={v.Major}.{v.Minor}.{v.Build}.{v.Revision} flags={Hex((int)x.Flags)} key={Blob(x.PublicKeyOrToken)} culture={Str(x.Culture)} hash={Blob(x.HashValue)}");
        }
        for (int i = 1; i <= Rows(TableIndex.File); i++)
        {
            var x = r.GetAssemblyFile(MetadataTokens.AssemblyFileHandle(i));
            Line($"file {i} meta={(x.ContainsMetadata ? 1 : 0)} name={Str(x.Name)} hash={Blob(x.HashValue)}");
        }
        for (int i = 1; i <= Rows(TableIndex.ExportedType); i++)
        {
            var x = r.GetExportedType(MetadataTokens.ExportedTypeHandle(i));
            Line($"exported {i} flags={Hex((int)x.Attributes)} typedef={Hex(x.GetTypeDefinitionId())} name={Str(x.Name)} ns={Str(x.Namespace)} impl={Tok(x.Implementation)}");
        }
        for (int i = 1; i <= Rows(TableIndex.ManifestResource); i++)
        {
            var x = r.GetManifestResource(MetadataTokens.ManifestResourceHandle(i));
            Line($"resource {i} offset={x.Offset} flags={Hex((int)x.Attributes)} name={Str(x.Name)} impl={Tok(x.Implementation)}");
        }
        for (int i = 1; i <= Rows(TableIndex.GenericParam); i++)
        {
            var x = r.GetGenericParameter(MetadataTokens.GenericParameterHandle(i));
            Line($"gparam {i} owner={Tok(x.Parent)} index={x.Index} flags={Hex((int)x.Attributes)} name={Str(x.Name)} constraints={Try(() => RidList(x.GetConstraints().Select(h => (EntityHandle)h)))}");
        }
        for (int i = 1; i <= Rows(TableIndex.GenericParamConstraint); i++)
        {
            var x = r.GetGenericParameterConstraint(MetadataTokens.GenericParameterConstraintHandle(i));
            Line($"gpconstraint {i} owner={Tok(x.Parameter)} type={Tok(x.Type)}");
        }
        for (int i = 1; i <= Rows(TableIndex.MethodSpec); i++)
        {
            var x = r.GetMethodSpecification(MetadataTokens.MethodSpecificationHandle(i));
            Line($"methodspec {i} method={Tok(x.Method)} inst={Try(() => string.Join(",", x.DecodeSignature(Sig, null)))}");
        }
        var us = default(UserStringHandle);
        while (true)
        {
            us = r.GetNextHandle(us);
            if (us.IsNil) break;
            Line($"us {MetadataTokens.GetHeapOffset(us)} \"{Try(() => Esc(r.GetUserString(us)))}\"");
        }
    }

    void Body(int rva)
    {
        MethodBodyBlock body;
        try { body = pe.GetMethodBody(rva); }
        catch { Line("  body ERR"); return; }
        var il = body.GetILBytes();
        Line($"  body maxstack={body.MaxStack} locals={Tok(body.LocalSignature)} init={(body.LocalVariablesInitialized ? 1 : 0)} code={il.Length}");
        foreach (var e in body.ExceptionRegions)
        {
            string extra = e.Kind == ExceptionRegionKind.Catch ? Tok(e.CatchType)
                : e.Kind == ExceptionRegionKind.Filter ? e.FilterOffset.ToString() : "-";
            Line($"  eh kind={(int)e.Kind} try={e.TryOffset}+{e.TryLength} handler={e.HandlerOffset}+{e.HandlerLength} extra={extra}");
        }
        Il.Dump(il, this.Line);
    }
}

static class Il
{
    static readonly Dictionary<ushort, (string Name, OperandType Operand)> Codes = Build();

    static Dictionary<ushort, (string, OperandType)> Build()
    {
        var map = new Dictionary<ushort, (string, OperandType)>();
        foreach (var f in typeof(OpCodes).GetFields(BindingFlags.Public | BindingFlags.Static))
        {
            var op = (OpCode)f.GetValue(null)!;
            if (op.Name!.StartsWith("prefix")) continue;
            map[(ushort)op.Value] = (op.Name, op.OperandType);
        }
        map.TryAdd(0xfe19, ("no.", OperandType.ShortInlineI));
        return map;
    }

    public static void Dump(byte[] il, Action<string> line)
    {
        int pos = 0;
        while (pos < il.Length)
        {
            int offset = pos;
            try
            {
                ushort value = il[pos++];
                if (value == 0xfe) value = (ushort)(0xfe00 | il[pos++]);
                if (!Codes.TryGetValue(value, out var op)) { line("  IL ERR"); return; }
                string operand = "";
                switch (op.Operand)
                {
                    case OperandType.InlineNone: break;
                    case OperandType.ShortInlineBrTarget: { sbyte d = (sbyte)Need(il, pos, 1)[pos]; pos += 1; operand = " " + ((long)pos + d); break; }
                    case OperandType.InlineBrTarget: { int d = BitConverter.ToInt32(Need(il, pos, 4), pos); pos += 4; operand = " " + ((long)pos + d); break; }
                    case OperandType.ShortInlineI: operand = " " + (sbyte)Need(il, pos, 1)[pos]; pos += 1; break;
                    case OperandType.InlineI: operand = " " + BitConverter.ToInt32(Need(il, pos, 4), pos); pos += 4; break;
                    case OperandType.InlineI8: operand = " " + BitConverter.ToInt64(Need(il, pos, 8), pos); pos += 8; break;
                    case OperandType.ShortInlineR: operand = " 0x" + BitConverter.ToUInt32(Need(il, pos, 4), pos).ToString("x8"); pos += 4; break;
                    case OperandType.InlineR: operand = " 0x" + BitConverter.ToUInt64(Need(il, pos, 8), pos).ToString("x16"); pos += 8; break;
                    case OperandType.ShortInlineVar: operand = " " + Need(il, pos, 1)[pos]; pos += 1; break;
                    case OperandType.InlineVar: operand = " " + BitConverter.ToUInt16(Need(il, pos, 2), pos); pos += 2; break;
                    case OperandType.InlineSwitch:
                    {
                        uint n = BitConverter.ToUInt32(Need(il, pos, 4), pos); pos += 4;
                        if (n > (il.Length - pos) / 4) { line("  IL ERR"); return; }
                        var deltas = new int[n];
                        for (int k = 0; k < n; k++) { deltas[k] = BitConverter.ToInt32(il, pos); pos += 4; }
                        operand = " (" + string.Join(",", deltas.Select(d => ((long)pos + d).ToString())) + ")";
                        break;
                    }
                    default: operand = " 0x" + BitConverter.ToUInt32(Need(il, pos, 4), pos).ToString("x8"); pos += 4; break;
                }
                line($"  IL_{offset:x4} {op.Name}{operand}");
            }
            catch (IndexOutOfRangeException) { line("  IL ERR"); return; }
        }
    }

    static byte[] Need(byte[] il, int pos, int n)
    {
        if (pos + n > il.Length) throw new IndexOutOfRangeException();
        return il;
    }
}

sealed class SigProvider : ISignatureTypeProvider<string, object>
{
    static string Tok(EntityHandle h) => "0x" + MetadataTokens.GetToken(h).ToString("x8");
    static string Kind(byte raw) => raw == 0x12 ? "class " : raw == 0x11 ? "valuetype " : "";

    public static string Method(MethodSignature<string> s)
    {
        var b = new StringBuilder();
        b.Append("[0x").Append(s.Header.RawValue.ToString("x2")).Append(" g").Append(s.GenericParameterCount).Append("] ")
         .Append(s.ReturnType).Append('(');
        for (int i = 0; i < s.ParameterTypes.Length; i++)
        {
            if (i > 0) b.Append(',');
            if (i == s.RequiredParameterCount) b.Append("...,");
            b.Append(s.ParameterTypes[i]);
        }
        return b.Append(')').ToString();
    }

    public string GetPrimitiveType(PrimitiveTypeCode c) => c switch
    {
        PrimitiveTypeCode.Void => "void", PrimitiveTypeCode.Boolean => "bool", PrimitiveTypeCode.Char => "char",
        PrimitiveTypeCode.SByte => "i1", PrimitiveTypeCode.Byte => "u1", PrimitiveTypeCode.Int16 => "i2",
        PrimitiveTypeCode.UInt16 => "u2", PrimitiveTypeCode.Int32 => "i4", PrimitiveTypeCode.UInt32 => "u4",
        PrimitiveTypeCode.Int64 => "i8", PrimitiveTypeCode.UInt64 => "u8", PrimitiveTypeCode.Single => "r4",
        PrimitiveTypeCode.Double => "r8", PrimitiveTypeCode.String => "string", PrimitiveTypeCode.Object => "object",
        PrimitiveTypeCode.IntPtr => "i", PrimitiveTypeCode.UIntPtr => "u", PrimitiveTypeCode.TypedReference => "typedref",
        _ => "?" + (int)c,
    };
    public string GetTypeFromDefinition(MetadataReader r, TypeDefinitionHandle h, byte raw) => Kind(raw) + Tok(h);
    public string GetTypeFromReference(MetadataReader r, TypeReferenceHandle h, byte raw) => Kind(raw) + Tok(h);
    public string GetTypeFromSpecification(MetadataReader r, object c, TypeSpecificationHandle h, byte raw) => "spec " + Tok(h);
    public string GetSZArrayType(string e) => e + "[]";
    public string GetArrayType(string e, ArrayShape s) =>
        $"{e}[rank={s.Rank};sizes={string.Join(",", s.Sizes)};lb={string.Join(",", s.LowerBounds)}]";
    public string GetByReferenceType(string e) => e + "&";
    public string GetPointerType(string e) => e + "*";
    public string GetGenericInstantiation(string g, ImmutableArray<string> a) => g + "<" + string.Join(",", a) + ">";
    public string GetGenericTypeParameter(object c, int i) => "!" + i;
    public string GetGenericMethodParameter(object c, int i) => "!!" + i;
    public string GetFunctionPointerType(MethodSignature<string> s) => "fnptr(" + Method(s) + ")";
    public string GetModifiedType(string m, string t, bool req) => (req ? "modreq(" : "modopt(") + m + ") " + t;
    public string GetPinnedType(string e) => "pinned " + e;
}
