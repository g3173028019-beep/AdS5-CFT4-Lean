import AdS5CFT4.Perturbative.BMNTwoLoopCosine
import Mathlib.Data.Fin.Rev

/-! Actual Hermitian norm of the length J+2 periodic two-impurity
coordinate Bethe state in the ordered site basis. The earlier
gap-space bilinear covector is reused only as a mathematical
identity; the true spin-chain norm additionally counts every
position pair and uses complex conjugation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheTwo
open Complex Finset
open scoped ComplexConjugate
open AdS5CFT4.Perturbative.BMN.TwoLoop (modeF pair phase_pow reflected cosine_norm)

abbrev Sites(L:ℕ):= {p:Fin L×Fin L // p.1<p.2}
abbrev GapPositions(J:ℕ):=Σ r:Fin (J+1),Fin (J+1-(r:ℕ))

def gapPositions(J:ℕ):Sites (J+2)≃GapPositions J where
  toFun p:=
    ⟨⟨(p.val.2:ℕ)-(p.val.1:ℕ)-1,by have H:=p.property;have K:=p.val.2.isLt;omega⟩,
      ⟨(p.val.1:ℕ),by change (p.val.1:ℕ)<J+1-((p.val.2:ℕ)-(p.val.1:ℕ)-1);have H:=p.property;have K:=p.val.2.isLt;omega⟩⟩
  invFun q:=
    ⟨(⟨(q.2:ℕ),by have H:=q.2.isLt;omega⟩,
      ⟨(q.2:ℕ)+(q.1:ℕ)+1,by have H:=q.2.isLt;have K:=q.1.isLt;omega⟩),by simp⟩
  left_inv p:=by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change (p.val.1:ℕ)+((p.val.2:ℕ)-(p.val.1:ℕ)-1)+1=(p.val.2:ℕ)
      have H:=p.property
      omega
  right_inv q:=by
    rcases q with ⟨r,i⟩
    apply Sigma.ext
    · apply Fin.ext
      dsimp
      omega
    · apply (Fin.heq_ext_iff _).2
      · rfl
      · congr 1
        change (i:ℕ)+(r:ℕ)+1-(i:ℕ)-1=(r:ℕ)
        omega

def siteWave(J:ℕ)(z:ℂ)(p:Sites (J+2)):ℂ:=modeF z ((p.val.2:ℕ)-(p.val.1:ℕ)-1)
def siteNorm(J:ℕ)(z:ℂ):ℝ:=∑p:Sites (J+2),‖siteWave J z p‖^2

theorem true_weighted_norm(J:ℕ)(z:ℂ):
    siteNorm J z=∑r:Fin (J+1),((J+1-(r:ℕ):ℕ):ℝ)*‖modeF z r‖^2:=by
  unfold siteNorm
  rw [Fintype.sum_equiv (gapPositions J) _ (fun q:GapPositions J=>‖modeF z q.1‖^2)]
  · rw [Fintype.sum_sigma]
    simp
  · intro p
    rfl

theorem phase_conj(z:ℂ)(h:‖z‖=1)(Z:z≠0)(r:ℕ):
    conj (modeF z r)=z*modeF z r:=by
  rw [phase_pow Z]
  have C:conj z=z⁻¹:=(Complex.inv_eq_conj h).symm
  have D:conj (z⁻¹)=z:=by rw [map_inv₀,C,inv_inv]
  simp only [map_add,map_mul,map_pow,C,D,mul_add]
  have E:z*((z⁻¹)^r*z⁻¹)=(z⁻¹)^r:=by
    rw [mul_comm z,mul_assoc,inv_mul_cancel₀ Z,mul_one]
  rw [E]
  ring

theorem hermitian_gap_sum(J:ℕ)(z:ℂ)(h:‖z‖=1)(per:z^(J+1)=1)(nz:z^2≠1):
    ∑r:Fin (J+1),‖modeF z r‖^2=2*(J+1:ℕ):=by
  have Z:z≠0:=by intro E;rw [E,norm_zero] at h;norm_num at h
  have A(r:ℕ):((‖modeF z r‖^2:ℝ):ℂ)=z*(modeF z r*modeF z r):=by
    rw [Complex.ofReal_pow,←Complex.mul_conj',phase_conj z h Z r]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [A]
  rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun r:ℕ=>modeF z r*modeF z r) (J+1)]
  change z*pair J (modeF z) (modeF z)=_
  push_cast
  rw [cosine_norm Z per nz]
  field_simp [Z]
  push_cast <;> ring

theorem weighted_symmetry(J:ℕ)(z:ℂ)(Z:z≠0)(per:z^(J+1)=1):
    (∑r:Fin (J+1),((J+1-(r:ℕ):ℕ):ℝ)*‖modeF z r‖^2)=
      ∑r:Fin (J+1),((r:ℝ)+1)*‖modeF z r‖^2:=by
  calc _=(∑r:Fin (J+1),((J+1-((Fin.revPerm r:Fin (J+1)):ℕ):ℕ):ℝ)*‖modeF z (Fin.revPerm r)‖^2):=
      (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (J+1))) _).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro r _
      have H:((Fin.revPerm r:Fin (J+1)):ℕ)=J-(r:ℕ):=by simp [Fin.revPerm,Fin.rev]
      rw [H,reflected Z per (by have :=r.isLt;omega),
        show J+1-(J-(r:ℕ))=(r:ℕ)+1 by have:=r.isLt;omega]
      push_cast
      rfl

theorem true_periodic_norm(J:ℕ)(z:ℂ)(h:‖z‖=1)(per:z^(J+1)=1)(nz:z^2≠1):
    siteNorm J z=((J:ℝ)+2)*(J+1):=by
  have Z:z≠0:=by intro E;rw [E,norm_zero] at h;norm_num at h
  have P:=weighted_symmetry J z Z per
  have E:2*siteNorm J z=((J:ℝ)+2)*∑r:Fin (J+1),‖modeF z r‖^2:=by
    rw [true_weighted_norm,two_mul]
    nth_rw 2 [P]
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have R:(r:ℕ)≤J+1:=r.isLt.le
    push_cast [Nat.cast_sub R]
    ring
  rw [hermitian_gap_sum J z h per nz] at E
  push_cast at E
  linarith
#print axioms true_weighted_norm
#print axioms true_periodic_norm
end AdS5CFT4.Perturbative.BetheTwo
