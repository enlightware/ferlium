# Strings

A string is a sequence of Unicode grapheme clusters, the characters a reader sees.

## Characters

The length of a string is its number of characters:

```ferlium
len("a🇫🇷b")
```

This gives `3`.

Iterating over a string yields each character as a string:

```ferlium
let mut characters = [];
for character in "a🇫🇷b" {
    array_append(characters, character);
};
characters
```

This gives `["a", "🇫🇷", "b"]`.

## Slices

Strings can be sliced by specifying character positions:

```ferlium
let s = "a🇫🇷bc";
slice(s, 1, 3)
```

This gives `"🇫🇷b"`.
The slice starts at character position `1` and stops before position `3`.

## Transforming text

You can chain transformations:

```ferlium
"  Léa  " |> string_trim() |> uppercase()
```

This gives `"LÉA"`.

## Parsing numbers

Strings can be parsed into `int` and `float` numbers with `parse_int` and `parse_float`.
As parsing can fail, these functions return an `Option<int>` and an `Option<float>`.

```ferlium
(parse_int("42"), parse_int("four"), parse_float("1.5"))
```

This gives `(Some(42), None, Some(1.5))`.

## UTF-8 byte length

Use `string_byte_len` to count the bytes in a string's UTF-8 encoding.

```ferlium
string_byte_len("a🇫🇷b")
```

This gives `10`. The flag takes eight bytes, and `a` and `b` take one byte each.

## What comes next

The next chapter covers sequence processing, including [splitting strings](./sequence-processing.md#splitting-strings).
