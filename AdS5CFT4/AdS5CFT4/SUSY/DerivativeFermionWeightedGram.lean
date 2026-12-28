import AdS5CFT4.SUSY.DerivativeFermionExteriorBasis
import AdS5CFT4.SUSY.DerivativeFermionRadialGram
/-! Positive actual free radial Gram of all finite-color marked
fermion derivative-mode exterior packets. Each occupied mode has
the independent singleton oscillator norm 1/(n+1); exterior
basis uses the true Pauli ordering. No artificial orthonormal
trace basis or large-N simplification. -/
noncomputable section
open Matrix BigOperators Finset
namespace AdS5CFT4.SUSY.DerivativeFermion
def weight {K N:ℕ}(i:Ix K N):ℝ:=radialWeight ((ixEquiv K N).symm i).1.val
def packetWeight {K N:ℕ}(s:Finset (Ix K N)):ℝ:=∏i∈s,weight i
lemma weight_pos{K N:ℕ}(i:Ix K N):0<weight i:=radialWeight_pos _
lemma packetWeight_pos{K N:ℕ}(s:Finset (Ix K N)):0<packetWeight s:=by
 unfold packetWeight;exact Finset.prod_pos (fun i _=>weight_pos i)
lemma weight_insert{K N:ℕ}(i:Ix K N)(s:Finset (Ix K N))(h:i∉s):
 packetWeight (Insert.insert i s)=weight i*packetWeight s:=by simp [packetWeight,h]
def gram {K N:ℕ}(u v:Fock K N):ℂ:=
 ∑s:Finset (Ix K N),(packetWeight s:ℂ)*star ((ebasis K N).repr u s)*((ebasis K N).repr v s)
lemma gram_basis {K N:ℕ}(s t:Finset (Ix K N)):
 gram (ebasis K N s) (ebasis K N t)=if s=t then (packetWeight s:ℂ) else 0:=by
 unfold gram
 simp only [Module.Basis.repr_self_apply]
 by_cases H:s=t
 · subst t;simp [eq_comm]
 · simp [H,Ne.symm H,eq_comm]
lemma gram_hermitian{K N:ℕ}(u v:Fock K N):star (gram u v)=gram v u:=by
 unfold gram
 simp only [Complex.star_def,map_sum,map_mul,Complex.conj_ofReal,Complex.conj_conj]
 apply Finset.sum_congr rfl
 intro s _
 ring
lemma gram_add_right{K N:ℕ}(u v w:Fock K N):gram u (v+w)=gram u v+gram u w:=by
 unfold gram;simp [map_add,Finsupp.add_apply,mul_add,Finset.sum_add_distrib]
lemma gram_smul_right{K N:ℕ}(z:ℂ)(u v:Fock K N):gram u (z • v)=z*gram u v:=by
 unfold gram
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 simp [map_smul,Finsupp.smul_apply,smul_eq_mul]
 ring
lemma gram_add_left{K N:ℕ}(u v w:Fock K N):gram (u+v) w=gram u w+gram v w:=by
 have E:=congrArg (starRingEnd ℂ) (gram_add_right w u v)
 simpa only [starRingEnd_apply,gram_hermitian,map_add] using E
lemma gram_smul_left{K N:ℕ}(z:ℂ)(u v:Fock K N):gram (z • u) v=star z*gram u v:=by
 have E:=congrArg (starRingEnd ℂ) (gram_smul_right z v u)
 simpa only [starRingEnd_apply,gram_hermitian,map_mul] using E
@[simp] lemma gram_zero_left{K N:ℕ}(v:Fock K N):gram 0 v=0:=by simp [gram]
@[simp] lemma gram_zero_right{K N:ℕ}(v:Fock K N):gram v 0=0:=by simp [gram]
theorem gram_self{K N:ℕ}(u:Fock K N):
 (gram u u).re=∑s:Finset (Ix K N),packetWeight s*Complex.normSq ((ebasis K N).repr u s):=by
 unfold gram
 rw [Complex.re_sum]
 apply Finset.sum_congr rfl
 intro s _
 rw [mul_assoc,Complex.star_def,←Complex.normSq_eq_conj_mul_self]
 simp
theorem gram_nonneg{K N:ℕ}(u:Fock K N):0≤(gram u u).re:=by
 rw [gram_self]
 exact Finset.sum_nonneg (fun s _=>mul_nonneg (packetWeight_pos s).le (Complex.normSq_nonneg _))
theorem gram_positive{K N:ℕ}(u:Fock K N)(h:u≠0):0<(gram u u).re:=by
 rw [gram_self]
 have H:(ebasis K N).repr u≠0:=by intro h0;apply h;exact (ebasis K N).repr.injective (by simpa using h0)
 obtain ⟨s,hs⟩:∃s,(ebasis K N).repr u s≠0:=by
  by_contra E
  push_neg at E
  apply H
  ext s
  simp [E]
 exact lt_of_lt_of_le (mul_pos (packetWeight_pos s) (Complex.normSq_pos.mpr hs))
  (Finset.single_le_sum (f:=fun s=>packetWeight s*Complex.normSq ((ebasis K N).repr u s))
   (fun s _=>mul_nonneg (packetWeight_pos s).le (Complex.normSq_nonneg _)) (Finset.mem_univ s))
def gramRight{K N:ℕ}(u:Fock K N):Fock K N→ₗ[ℂ]ℂ where
 toFun:=gram u
 map_add':=gram_add_right u
 map_smul' z v:=by rw [gram_smul_right];rfl
def Adj{K N:ℕ}(A B:Op K N):Prop:=∀u v,gram (A u) v=gram u (B v)
theorem adjoint_extend{K N:ℕ}(A B:Op K N)
 (h:∀s t:Finset (Ix K N),gram (A (ebasis K N s)) (ebasis K N t)=gram (ebasis K N s) (B (ebasis K N t))):Adj A B:=by
 have H(s:Finset (Ix K N)):gramRight (A (ebasis K N s))=(gramRight (ebasis K N s)).comp B:=by
  apply (ebasis K N).ext
  intro t
  exact h s t
 intro u v
 have E:(gramRight v).comp A=gramRight (B v):=by
  apply (ebasis K N).ext
  intro t
  have T:=LinearMap.congr_fun (H t) v
  change gram (A (ebasis K N t)) v=gram (ebasis K N t) (B v) at T
  change gram v (A (ebasis K N t))=gram (B v) (ebasis K N t)
  simpa only [gram_hermitian] using congrArg star T
 have T:=LinearMap.congr_fun E u
 change gram v (A u)=gram (B v) u at T
 simpa only [gram_hermitian] using congrArg star T

#print axioms gram_basis
#print axioms gram_positive
#print axioms adjoint_extend
end AdS5CFT4.SUSY.DerivativeFermion
