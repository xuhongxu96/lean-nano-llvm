"""Checks our interpreter against models written from LLVM's Language Reference.

Unlike the llubi comparison (`dt`), nothing here takes another implementation's answer for the
truth: every rule computes, in Python and from the LangRef text alone, the *set* of outcomes the
manual allows. See `difftest/README.md`, section 9.
"""
