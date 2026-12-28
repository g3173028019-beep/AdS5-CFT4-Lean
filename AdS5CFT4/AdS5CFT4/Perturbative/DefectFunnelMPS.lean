import AdS5CFT4.Localization.RankJumpMoment
import AdS5CFT4.Perturbative.QuarticMixing
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Literal D3-D5 rank-jump tree scalar one-point function.
The source background on x3>0 is (-t_i/x3)⊕0, with t_i
the actual finite spin-(k−1)/2 Nahm representation.
Use its independently checked geometric/gauge background,
not a determinant-overlap hypothesis. The MPS is the
trace of the actual color product evaluated on that block. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectMPS
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative AdS5CFT4.Localization.RankJumpNahm
open scoped ComplexConjugate

def zeroBlock(k n:ℕ)(T:M k):Matrix (Fin k⊕Fin n) (Fin k⊕Fin n) ℂ:=
  Matrix.fromBlocks T 0 0 0

theorem zeroBlock_mul(k n:ℕ)(A B:M k):
    zeroBlock k n (A*B)=zeroBlock k n A*zeroBlock k n B:=by
  simp [zeroBlock,Matrix.fromBlocks_multiply]

theorem zeroBlock_trace(k n:ℕ)(A:M k):(zeroBlock k n A).trace=A.trace:=by
  simp [zeroBlock,Matrix.trace_fromBlocks]

def embed(k n:ℕ)(A:M k):M (k+n):=
  Matrix.reindexRingEquiv ℂ finSumFinEquiv (zeroBlock k n A)

theorem embed_mul(k n:ℕ)(A B:M k):embed k n (A*B)=embed k n A*embed k n B:=by
  rw [embed,zeroBlock_mul,map_mul]
  rfl

theorem embed_trace(k n:ℕ)(A:M k):(embed k n A).trace=A.trace:=by
  rw [←zeroBlock_trace k n A]
  unfold embed Matrix.trace Matrix.diag
  change (∑i:Fin (k+n),zeroBlock k n A (finSumFinEquiv.symm i) (finSumFinEquiv.symm i))=_
  exact Equiv.sum_comp finSumFinEquiv.symm (fun i : Fin k ⊕ Fin n => zeroBlock k n A i i)

def generator(k:ℕ)(f:Bool):M k:=if f then Y k else X k

def funnel(k n:ℕ)(z:ℝ)(f:Bool):M (k+n):=
  embed k n (((-(z:ℂ)⁻¹):ℂ) • generator k f)

def chainProduct(k:ℕ)(w:Word):M k:=
  (w.map (generator k)).prod

def mps(k:ℕ)(w:Word):ℂ:=(chainProduct k w).trace

theorem chain_word(k:ℕ)(w:Word):chainProduct k w=valueWord (X k) (Y k) w:=by
  induction w with
  | nil=>simp [chainProduct,valueWord]
  | cons f w ih=>simp [chainProduct,generator,valueWord,←ih]

theorem scaled_word(k:ℕ)(a:ℂ)(w:Word):
    valueWord (a • X k) (a • Y k) w=a^w.length • chainProduct k w:=by
  induction w with
  | nil=>simp [valueWord,chainProduct]
  | cons f w ih=>
    have C : (if f then a • Y k else a • X k) = a • generator k f := by
      cases f <;> rfl
    change (if f then a • Y k else a • X k) * valueWord (a • X k) (a • Y k) w =
        a^(w.length+1) • (generator k f * chainProduct k w)
    rw [C,ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, mul_comm (a^w.length) a]

theorem embedded_word(k n:ℕ)(A B:M k)(w:Word)(hw:w≠[]):
    valueWord (embed k n A) (embed k n B) w=embed k n (valueWord A B w):=by
  induction w with
  | nil=>contradiction
  | cons f w ih=>
    cases w with
    | nil=>cases f <;>simp [valueWord]
    | cons g w=>
      change (if f then embed k n B else embed k n A) * valueWord (embed k n A) (embed k n B) (g::w) =
        embed k n ((if f then B else A)*valueWord A B (g::w))
      rw [ih (by simp)]
      cases f <;> exact (embed_mul k n _ _).symm

/-- Every nonempty actual trace polynomial read on the full
rank-(k+n) color matrices has exactly the MPS coefficient
times the required z^{-length} factor. -/
theorem physical_mps(k n:ℕ)(z:ℝ)(w:Word)(hw:w≠[]):
    readAt (funnel k n z false) (funnel k n z true)
      (obs w:Pol (Fin (k+n)) ℂ)=(-(z:ℂ)⁻¹)^w.length*mps k w:=by
  rw [obs_at]
  change (valueWord (embed k n ((-(z:ℂ)⁻¹) • X k)) (embed k n ((-(z:ℂ)⁻¹) • Y k)) w).trace = _
  rw [embedded_word _ _ _ _ _ hw,embed_trace,scaled_word,Matrix.trace_smul]
  rfl

/-- True linear overlap of a spin-chain amplitude with the
MPS, on an arbitrary finite family of physical words of one
length, not only on an individual basis word. -/
def overlap(k:ℕ)(W:List (Word × ℂ)):ℂ:=(W.map (fun w=>w.2*mps k w.1)).sum

def traceState(N:ℕ)(W:List (Word × ℂ)):Pol (Fin N) ℂ:=
  (W.map (fun w=>C w.2*obs w.1)).sum

theorem actual_overlap(k n L:ℕ)(z:ℝ)(W:List (Word × ℂ))
    (hL:0<L)(hW:∀w∈W,w.1.length=L):
    readAt (funnel k n z false) (funnel k n z true) (traceState (k+n) W)=
      (-(z:ℂ)⁻¹)^L*overlap k W:=by
  induction W with
  | nil=>simp [traceState,overlap]
  | cons w W ih=>
    have H:w.1≠[]:=by intro E;have T:=hW w (by simp);rw [E,List.length_nil] at T;omega
    have H' : ∀u∈W,u.1.length=L := fun u hu => hW u (by simp [hu])
    change readAt (funnel k n z false) (funnel k n z true) (C w.2*obs w.1 + traceState (k+n) W) =
        (-(z:ℂ)⁻¹)^L*(w.2*mps k w.1 + overlap k W)
    rw [map_add,map_mul,show readAt (funnel k n z false) (funnel k n z true) (C w.2)=w.2 by simp [readAt],
      physical_mps k n z w.1 H,hW w (by simp),ih H']
    ring

#print axioms physical_mps
#print axioms actual_overlap
end AdS5CFT4.Perturbative.DefectMPS
