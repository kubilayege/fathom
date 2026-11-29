// Exercises Newtonsoft.Json so library.sh can compare the original library
// with the one Fathom decompiled and Roslyn recompiled.
using System;
using System.Collections.Generic;
using System.Globalization;
using Newtonsoft.Json;
using Newtonsoft.Json.Linq;
using Newtonsoft.Json.Converters;
using Newtonsoft.Json.Serialization;

public enum Color { Red = 1, Green = 2, Blue = 4 }
[Flags] public enum Access { None = 0, Read = 1, Write = 2 }

public class Address { public string Street { get; set; } public int? Zip { get; set; } }
public class Person
{
    public string Name { get; set; }
    public int Age { get; set; }
    public double Score;
    public DateTime Born { get; set; }
    public Color Favorite { get; set; }
    public Access Rights { get; set; }
    public List<Address> Addresses { get; set; } = new List<Address>();
    public Dictionary<string, decimal> Balances { get; set; } = new Dictionary<string, decimal>();
    [JsonIgnore] public string Secret { get; set; }
    [JsonProperty("nick")] public string Nickname { get; set; }
    public Guid Id { get; set; }
    public byte[] Blob { get; set; }
    public TimeSpan Span { get; set; }
    public object Anything { get; set; }
}

public static class Program
{
    public static int Main()
    {
        CultureInfo.DefaultThreadCurrentCulture = CultureInfo.InvariantCulture;
        CultureInfo.CurrentCulture = CultureInfo.InvariantCulture;
        var p = new Person
        {
            Name = "Ada \"Lovelace\" \u00e9\u4e16", Age = 36, Score = 3.14159e-7, Born = new DateTime(1815, 12, 10, 1, 2, 3, DateTimeKind.Utc),
            Favorite = Color.Blue, Rights = Access.Read | Access.Write, Secret = "x", Nickname = "ada",
            Id = new Guid("01234567-89ab-cdef-0123-456789abcdef"), Blob = new byte[] { 0, 1, 2, 255 }, Span = TimeSpan.FromMinutes(90),
            Anything = new object[] { 1, "two", 3.0, null, true },
        };
        p.Addresses.Add(new Address { Street = "Main", Zip = 12345 });
        p.Addresses.Add(new Address { Street = null, Zip = null });
        p.Balances["a"] = 1.5m; p.Balances["b"] = -0.0001m;
        string json = JsonConvert.SerializeObject(p, Formatting.Indented);
        Console.WriteLine(json);
        Console.WriteLine(JsonConvert.SerializeObject(p, new JsonSerializerSettings { ContractResolver = new CamelCasePropertyNamesContractResolver(), NullValueHandling = NullValueHandling.Ignore, Converters = { new StringEnumConverter() } }));
        var back = JsonConvert.DeserializeObject<Person>(json);
        Console.WriteLine(back.Name + "|" + back.Age + "|" + back.Score.ToString("R") + "|" + back.Born.ToString("o") + "|" + back.Favorite + "|" + back.Rights + "|" + back.Addresses.Count + "|" + back.Balances["b"] + "|" + back.Nickname + "|" + back.Secret + "|" + back.Id + "|" + BitConverter.ToString(back.Blob) + "|" + back.Span);
        var obj = JObject.Parse("{\"a\":[1,2,{\"b\":null,\"c\":1e400,\"d\":\"\\u0041\"}],\"e\":true,\"f\":-12345678901234567890}");
        Console.WriteLine(obj.ToString(Formatting.None));
        Console.WriteLine(obj["a"][2]["d"] + " " + obj.SelectToken("a[1]") + " " + obj["f"].Type);
        foreach (var token in obj.Descendants()) Console.Write(token.Type + ";");
        Console.WriteLine();
        try { JsonConvert.DeserializeObject<Person>("{\"Age\":\"notanumber\"}"); }
        catch (JsonException e) { Console.WriteLine(e.GetType().Name + ": " + e.Message); }
        try { JObject.Parse("{\"a\":"); }
        catch (JsonException e) { Console.WriteLine(e.GetType().Name + ": " + e.Message); }
        var arr = JArray.FromObject(new[] { 1, 2, 3 });
        arr.Add(new JValue(4.5)); arr.Insert(0, "zero"); arr.RemoveAt(2);
        Console.WriteLine(arr.ToString(Formatting.None) + " " + arr.Count);
        Console.WriteLine(JsonConvert.SerializeXmlNode(JsonConvert.DeserializeXmlNode("{\"root\":{\"x\":[1,2],\"@attr\":\"v\"}}")));
        var dict = JsonConvert.DeserializeObject<Dictionary<string, List<int?>>>("{\"k\":[1,null,3]}");
        Console.WriteLine(string.Join(",", dict["k"]));
        Console.WriteLine(JsonConvert.ToString(1.0 / 3) + " " + JsonConvert.ToString(float.NaN) + " " + JsonConvert.ToString('"'));
        return 0;
    }
}
