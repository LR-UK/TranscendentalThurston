# The Transcendental Thurston Theorem

A formalisation of the manuscript ["The transcendental Thurston theorem"](docs/TheTranscendentalThurstonTheorem.pdf), by Bogdanov, Drach, Prochorov and Rempe. (The current version of the manuscript, which is available on [Hexagon](https://hexagonmath.org/2612.00110v1), is mostly AI-written, based on prompts by the authors. The introduction is written by the authors; Section 2 has been comprehensively revised.)

## Abstract of the manuscript

Thurston's topological characterisation of post-critically finite rational maps has been a cornerstone of the dynamical study of polynomials and rational maps since the 1980s. Despite a number of advances, extensions to infinite-degree maps long required significant dynamical or function-theoretic assumptions. Van Strien very recently announced an AI-assisted proof of Thurston's theorem for transcendental entire functions. We extend this result further to obtain a complete Thurston characterisation theorem for post-singularly finite maps defined on an open subset of a compact Riemann surface, or more generally a compact complex one-dimensional manifold.

More precisely, let $W$ be a proper open subset of a compact connected Riemann surface $X$ of arbitrary genus. We prove that a post-singularly finite
quasiregular map from $W$ to $X$ has a holomorphic realisation if and only if it has no Thurston obstruction.

The proof also gives a new argument for the classical case of rational maps, which is of independent interest.

## Author comments on the manuscript

The introduction of the manuscript was written completely by the authors, with editorial assistance from AI. Section 2 was drafted by AI, but significantly revised by the authors to reach its current form. The remaining sections were drafted entirely by AI, based on our prompts and suggestions for the organisation of the proof. In particular, we suggested a conceptual overview of the proof, which is described in Section 3. Only the first sub-section
of Section 3 was corrected by hand by the authors.

We believe that the proof of a transcendental version of Thurston's theorem is an important milestone that deserves to be explained in a carefully written article that brings out the underlying ideas clearly for human readers, and we will continue to revise the manuscript in this spirit. Nonetheless, we hope that making the current, mostly AI-written, account available now may also be of benefit to the community, particularly those who wish to explore the proof further with AI assistance.

## Status of the Lean formalisation

This is a formalisation of the main results of the paper, with the exception of the general (disconnected) case. More precisely, the public statements cover the marked and finite-type transcendental Thurston criteria and the meromorphic, entire and rational criteria. The formalisation is still **conditional**. More precisely, the existence statements take explicit classical surface geometry hypotheses, which are classical results that have not yet been formalised. In particular, we assume correctness of the classical results of Hubbard and Masur. The hypotheses for the general surface case are specifically stated in [ClassicalInputs.lean](Thurston/Challenge/ClassicalInputs.lean). The proof of Thurston rigidity (which is a classical result) is unconditional. [Challenge.lean](Challenge.lean) · 

In the **spherical case**, a number of the classical analytic statements have been verified in Lean, so the inputs required for the genus 0 case, and in particular the meromorphic, entire and rational theorems, is considerably smaller. However, these results are still **conditional**. [ClassicalSphereInputs.lean](Thurston/Challenge/ClassicalSphereInputs.lean)

Lean checked all public theorem declarations. The repository includes a GitHub Actions workflow that builds the code, compares the public statements with the solution and checks the exported proofs. [Solution.lean](Solution.lean) · [Verification](docs/VERIFICATION.md)

## License

The Lean formalisation is licensed under [Apache 2.0](LICENSE). See [Third-party notices](THIRD_PARTY_NOTICES.md) for bundled dependencies. The manuscript retains its own license terms.
