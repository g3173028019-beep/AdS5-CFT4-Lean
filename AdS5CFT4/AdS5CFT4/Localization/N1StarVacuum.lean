import AdS5CFT4.Localization.N1StarPotential
import AdS5CFT4.Localization.RankJumpNahm
/-! # Explicit equal-mass fuzzy vacua at every finite rank
The already verified actual spin matrices X,Y,Z have the commutator
and Casimir normalizations. Their chiral scalar image i c J (c=m/√2)
satisfies the genuine N=1* F and D equations. The physical sign/phase
of the real transverse coordinates is convention-dependent; the
squared radius is independent of that phase. We prove actual
tracefree vacua and a finite-rank chiral superpotential, not the quantum
vacuum enumeration or absence of other complex F-flat orbits.
-/
noncomputable section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.N1StarVacuum
open RankJumpNahm
open N1StarPotential hiding F W energy
open BetaSuperpotential hiding W comm FX FY FZ energy
def chiral{k:ℕ}(c:ℂ)(T:RankJumpNahm.M k):RankJumpNahm.M k:=(Complex.I*c) • T
theorem spin_trace_free{k:ℕ}{T U V:RankJumpNahm.M k}(H:RankJumpNahm.comm U V=Complex.I • T):
    trace T=0:=by
  have J:=congrArg trace H
  simp [RankJumpNahm.comm,trace_mul_comm U V,trace_smul] at J
  exact J
theorem chiral_trace{k:ℕ}(c:ℂ){T U V:RankJumpNahm.M k}(H:RankJumpNahm.comm U V=Complex.I • T):
    trace (chiral c T)=0:=by simp [chiral,trace_smul,spin_trace_free H]
theorem x_trace (k:ℕ)(c:ℂ):trace (chiral c (X k))=0:=chiral_trace c YZ
theorem y_trace (k:ℕ)(c:ℂ):trace (chiral c (Y k))=0:=chiral_trace c ZX
theorem z_trace (k:ℕ)(c:ℂ):trace (chiral c (Z k))=0:=chiral_trace c XY
theorem chiral_F{k:ℕ}(c:ℂ){T U V:RankJumpNahm.M k}(H:RankJumpNahm.comm U V=Complex.I • T):
    N1StarPotential.F c (chiral c T) (chiral c U) (chiral c V)=0:=by
  unfold N1StarPotential.F chiral BetaSuperpotential.comm
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←smul_sub]
  rw [←RankJumpNahm.comm,H,smul_smul]
  have E:(Complex.I*c*(Complex.I*c))*Complex.I+c*(Complex.I*c)=0:=by
    rw [show (Complex.I*c*(Complex.I*c))*Complex.I=c^2*(Complex.I*Complex.I)*Complex.I by ring,Complex.I_mul_I]
    ring
  rw [←add_smul,E,zero_smul]
theorem chiral_normal{k:ℕ}(c:ℂ){T:RankJumpNahm.M k}(H:T.IsHermitian):
    BetaSuperpotential.comm (chiral c T) (chiral c T)ᴴ=0:=by
  unfold chiral BetaSuperpotential.comm
  rw [conjTranspose_smul,H.eq]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mul_comm (star (Complex.I*c)),sub_self]
theorem actual_vacuum(k:ℕ)(c:ℂ):
    N1StarPotential.energy c (chiral c (X k)) (chiral c (Y k)) (chiral c (Z k))=0:=by
  apply (N1StarPotential.zero_energy _ _ _ _).mpr
  refine ⟨chiral_F c YZ,chiral_F c ZX,chiral_F c XY,?_⟩
  simp [D,chiral_normal c (hermitianX k),chiral_normal c (hermitianY k),chiral_normal c (hermitianZ k)]
theorem chiral_casimir(k:ℕ)(c:ℂ):
    chiral c (X k)*chiral c (X k)+chiral c (Y k)*chiral c (Y k)+chiral c (Z k)*chiral c (Z k)=
      (-c^2*((k:ℂ)^2-1)/4) • (1:RankJumpNahm.M k):=by
  unfold chiral
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←smul_add]
  rw [casimir,smul_smul]
  congr 1
  calc _=c^2*(Complex.I*Complex.I)*(((k:ℂ)^2-1)/4):=by ring
       _=_:=by rw [Complex.I_mul_I];ring
theorem chiral_equal_trace{k:ℕ}(c:ℂ){T U V:RankJumpNahm.M k}(H:RankJumpNahm.comm U V=Complex.I • T)
    (K:RankJumpNahm.comm V T=Complex.I • U):
    trace (chiral c T*chiral c T)=trace (chiral c U*chiral c U):=by
  have E:trace (T*RankJumpNahm.comm U V)=trace (U*RankJumpNahm.comm V T):=by
    unfold RankJumpNahm.comm
    rw [Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub]
    simp only [←Matrix.mul_assoc]
    rw [trace_cycle T U V,trace_cycle T V U,trace_cycle V U T]
  rw [H,K,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul] at E
  have G:=mul_left_cancel₀ Complex.I_ne_zero E
  simp only [chiral,Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,smul_eq_mul,G]
theorem critical_value(k:ℕ)(c:ℂ):
    N1StarPotential.W c (chiral c (X k)) (chiral c (Y k)) (chiral c (Z k))=
      -c^3*(k:ℂ)*((k:ℂ)^2-1)/24:=by
  let A:=chiral c (X k);let B:=chiral c (Y k);let C:=chiral c (Z k)
  have P:BetaSuperpotential.W 1 A B C=trace ((BetaSuperpotential.comm A B)*C):=by
    unfold BetaSuperpotential.W BetaSuperpotential.comm
    simp only [one_smul,Matrix.sub_mul,trace_sub]
    rw [trace_cycle B A C]
  have H:N1StarPotential.F c C A B=0:=chiral_F c XY
  have Q:BetaSuperpotential.comm A B= -(c • C):=by
    unfold N1StarPotential.F at H
    exact eq_neg_of_add_eq_zero_left H
  have S:=congrArg trace (chiral_casimir k c)
  simp only [trace_add,trace_smul,trace_one,smul_eq_mul,Fintype.card_fin] at S
  change trace (A*A)+trace (B*B)+trace (C*C)=_ at S
  have J:trace (A*A)=trace (B*B):=chiral_equal_trace c YZ ZX
  have K:trace (B*B)=trace (C*C):=chiral_equal_trace c ZX XY
  change BetaSuperpotential.W 1 A B C+c/2*(trace (A*A)+trace (B*B)+trace (C*C))=_
  rw [P,Q,Matrix.neg_mul,Matrix.smul_mul,trace_neg,trace_smul,smul_eq_mul]
  rw [J,K] at S ⊢
  linear_combination (c/6)*S

def coordinate{k:ℕ}(α m:ℝ)(T:RankJumpNahm.M k):RankJumpNahm.M k:=((2*Real.pi*α*m:ℝ):ℂ) • T
theorem coordinate_radius(k:ℕ)(α m:ℝ):
    coordinate α m (X k)*coordinate α m (X k)+coordinate α m (Y k)*coordinate α m (Y k)+
      coordinate α m (Z k)*coordinate α m (Z k)=
    (((Real.pi*α*m)^2*((k:ℝ)^2-1):ℝ):ℂ) • (1:RankJumpNahm.M k):=by
  unfold coordinate
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←smul_add]
  rw [casimir,smul_smul]
  congr 1;push_cast;ring

#print axioms actual_vacuum
#print axioms critical_value
#print axioms coordinate_radius
end AdS5CFT4.Localization.N1StarVacuum
