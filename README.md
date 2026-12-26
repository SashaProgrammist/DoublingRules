# DoublingRules

**DoublingRules** is an experimental Lean 4 project dedicated to the formalization and investigation of algebraic doubling constructions.

The project aims to provide a general framework for constructing algebras through configurable doubling rules, rather than being restricted to a particular construction such as the Cayley–Dickson process.

Its primary motivation is mathematical: to understand why particular doubling rules are used in well-known constructions, what algebraic properties they preserve, and what limitations arise when attempting to generalize them.

## Mathematical Motivation

The Cayley–Dickson construction provides a well-known way to build increasingly complex algebras by repeatedly doubling an existing algebra.

Starting with the real numbers, it produces the complex numbers, quaternions, octonions, and further algebras.

However, the construction raises a broader question:

**Why are the doubling rules defined precisely this way?**

Could other rules produce different algebraic structures? Which properties can be preserved under repeated doubling? Are there fundamental limitations on what a doubling construction can achieve?

One of the long-term research goals of this project is to investigate whether there exist universal doubling rules that preserve particular algebraic structures, such as rings or fields, at every level of construction.

Rather than assuming that such rules exist or do not exist, DoublingRules aims to provide a formal framework in which these questions can be investigated rigorously.

## Core Concepts

### Numbers

The elements of a doubled algebra are represented recursively using `Number`.

An element at level zero belongs to the original base type. Each subsequent level consists of pairs of elements from the previous level.

This gives a general representation of iterated doubling without requiring a separate type definition for every algebra.

### Doubling Rules

A `Rule` describes how two components participate in a multiplication operation.

The current rule representation includes:

- **Branch selection** — choosing the left or right component of each operand.
- **Swapping** — exchanging the selected operands.
- **Sign** — determining the sign of the resulting term.
- **Conjugation** — optionally applying conjugation to either selected operand.
- **Placement** — determining where the resulting term is placed in the doubled structure.

A `Rules` structure combines a list of such rules with a base algebra and a user-defined conjugation function.

This separation allows different doubling constructions to be explored without changing the underlying representation.

### Algebraic Operations

The framework currently includes:

- Componentwise addition.
- Componentwise negation.
- Zero construction.
- Rule-driven multiplication.

Addition is defined independently of the multiplication rules, while multiplication is determined by the configured rule list.

### Conjugation

Conjugation is supplied by the user rather than being fixed by the framework.

This is important because conjugation is part of the mathematical definition of a particular doubling construction and should not be assumed to have universal properties.

Instead, individual theorems can specify precisely which properties of conjugation they require.

## Formalization in Lean 4

DoublingRules is written in Lean 4 and uses Mathlib.

The framework is intended to work with arbitrary base types equipped with user-defined operations and the axioms required by a particular construction.

It does not assume that the base type is necessarily a field, ring, or another predefined algebraic structure.

An important design principle is to make theorem assumptions explicit. Rather than requiring a large collection of algebraic properties everywhere, individual results should depend only on the properties actually needed for their proofs.

This makes it possible to investigate how algebraic properties propagate through different doubling constructions.

## Project Status

The project is experimental and under active development.

Currently implemented:

- Recursive representation of doubled elements.
- Configurable doubling rule representation.
- User-defined base algebra operations.
- User-defined conjugation.
- Componentwise addition, negation, and zero.
- Rule-driven multiplication.
- Initial formalization of additive properties.

The mathematical framework and its API may change as the project develops.

## Roadmap

### Construction Examples

- Formalize the classical Cayley–Dickson construction.
- Provide examples of complex numbers, quaternions, and octonions.
- Explore alternative doubling rules and their resulting algebras.

### Algebraic Properties

- Formalize multiplication-related properties.
- Investigate associativity, commutativity, distributivity, and other algebraic laws.
- Study the assumptions on the base algebra and conjugation needed to establish each property.

### Generalization and Research

- Investigate the relationship between doubling rules and preserved algebraic properties.
- Explore whether different rule systems can produce structures with properties absent from classical Cayley–Dickson algebras.
- Investigate the possibility of universal doubling rules.
- Work towards classifying doubling rules according to the algebraic properties they preserve.
- Study impossibility results and limitations of repeated algebraic doubling.

## Building

Requirements:

- Lean 4 (project toolchain: `v4.36.0`).
- Mathlib (managed through Lake).

Clone the repository:

```bash
git clone https://github.com/SashaProgrammist/DoublingRules.git
cd DoublingRules
```

Build the project:

```bash
lake exe cache get
lake build
```

## License

This project is licensed under the [Apache License 2.0](LICENSE).

## Author

**Александр**

[GitHub: SashaProgrammist](https://github.com/SashaProgrammist)
