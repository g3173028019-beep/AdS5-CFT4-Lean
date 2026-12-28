import AdS5CFT4.Perturbative.BargmannTransport
import AdS4CFT3.AngularCasimir
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.MvPolynomial.Funext
/-! Actual four-real-coordinate scalar solid harmonics, not S5
compactification harmonics. Reuse the already verified generic
Gaussian creation adjoint and ambient polynomial Casimir.
Surjectivity of the four-dimensional Cartesian Laplacian between
homogeneous shells follows by positive Fischer inner product;
the rank of its kernel gives the true (ℓ+1)² multiplicity on S3.
No assumption of the expected bulk descendant dimension. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG.Angular
open MvPolynomial Module Set Finset
open scoped BigOperators ComplexConjugate
open AdS4CFT3.AngularCasimir (flatLaplacian sphereCasimir sphereCasimir_harmonic_homogeneous)
open AdS5CFT4.Protected
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right actual_adjoint)
abbrev Axis:=Fin 4
abbrev P:=MvPolynomial Axis ℂ
abbrev Shell(k:ℕ):=homogeneousSubmodule Axis ℂ k

theorem shell_rank (k:ℕ):Module.finrank ℂ (Shell k)=(k+3).choose 3:=by
  let S:={d:Axis→₀ℕ|d.degree=k}
  let b:Sym Axis k≃S:=Sym.equivNatSum Axis k
  letI:Fintype S:=Fintype.ofEquiv (Sym Axis k) b
  unfold Shell
  rw [homogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank ℂ (restrictSupport ℂ S)=_
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℂ S),←Fintype.card_congr b,
    Sym.card_sym_eq_choose,Fintype.card_fin,show 4+k-1=k+3 by omega]
  simpa using (Nat.choose_symm (n:=k+3) (k:=k) (by omega)).symm

lemma shell_finite(k:ℕ):Module.Finite ℂ (Shell k):=
  Module.finite_of_finrank_pos (by rw [shell_rank];exact Nat.choose_pos (by omega))

def radiusSq:P:=∑i:Axis,X i^2

lemma radiusSq_ne:radiusSq≠0:=by
  intro h
  have z:=congrArg (eval (fun i:Axis=>if i=0 then (1:ℂ) else 0)) h
  simpa [radiusSq] using z

lemma radiusSq_hom:radiusSq.IsHomogeneous 2:=by
  apply IsHomogeneous.sum
  intro i hi
  simpa using (isHomogeneous_X ℂ i).pow 2

theorem lap_adj(p q:P):
    Gaussian.inner (radiusSq*p) q=Gaussian.inner p (flatLaplacian q):=by
  unfold radiusSq flatLaplacian
  rw [sum_mul,inner_sum_left,inner_sum_right]
  apply sum_congr rfl
  intro i hi
  rw [pow_two,mul_assoc,actual_adjoint,actual_adjoint]

def lapLinear:P→ₗ[ℂ]P where
  toFun:=flatLaplacian
  map_add' p q:=by unfold flatLaplacian; simp [map_add,sum_add_distrib]
  map_smul' a p:=by unfold flatLaplacian; simp [map_smul,←Finset.smul_sum]

theorem lap_hom (k:ℕ)(p:Shell (k+2)):(flatLaplacian (p:P)).IsHomogeneous k:=by
  unfold flatLaplacian
  apply IsHomogeneous.sum
  intro i hi
  have hd:(pderiv i (p:P)).IsHomogeneous (k+1):=by simpa using p.property.pderiv (i:=i)
  simpa using hd.pderiv (i:=i)

def homogeneousLap(k:ℕ):Shell (k+2)→ₗ[ℂ]Shell k where
  toFun p:=⟨flatLaplacian p.val,lap_hom k p⟩
  map_add' p q:=Subtype.ext (lapLinear.map_add p.val q.val)
  map_smul' a p:=Subtype.ext (lapLinear.map_smul a p.val)

def metricInsert(k:ℕ):Shell k→ₗ[ℂ]Shell (k+2) where
  toFun p:=⟨radiusSq*p.val,by have h:=radiusSq_hom.mul p.property;simpa [Nat.add_comm] using h⟩
  map_add' p q:=Subtype.ext (mul_add _ _ _)
  map_smul' a p:=Subtype.ext (mul_smul_comm _ _ _)

def radialLap(k:ℕ):Shell k→ₗ[ℂ]Shell k:=(homogeneousLap k).comp (metricInsert k)

lemma radialLap_read(k:ℕ)(p:Shell k):(radialLap k p:P)=flatLaplacian (radiusSq*(p:P)):=rfl

theorem radialLap_injective (k:ℕ):Function.Injective (radialLap k):=by
  have trivial(p:Shell k)(h:radialLap k p=0):p=0:=by
    have h0:flatLaplacian (radiusSq*(p:P))=0:=by rw [←radialLap_read,h];rfl
    have e:Gaussian.inner (radiusSq*(p:P)) (radiusSq*(p:P))=0:=by
      rw [lap_adj,h0];simp [Gaussian.inner_coeff]
    have z:radiusSq*(p:P)=0:=(Gaussian.inner_self_zero_iff _).mp e
    exact Subtype.ext ((mul_eq_zero.mp z).resolve_left radiusSq_ne)
  intro p q h
  apply sub_eq_zero.mp
  apply trivial
  rw [map_sub,h,sub_self]

theorem homogeneousLap_surjective(k:ℕ):Function.Surjective (homogeneousLap k):=by
  letI:=shell_finite k
  have h:Function.Surjective (radialLap k):=LinearMap.injective_iff_surjective.mp (radialLap_injective k)
  intro p
  obtain ⟨q,hq⟩:=h p
  exact ⟨metricInsert k q,hq⟩

def Harmonic(l:ℕ):Submodule ℂ (Shell l):=
  (lapLinear.comp (Shell l).subtype).ker

theorem harmonic_eq_ker (k:ℕ):Harmonic (k+2)=(homogeneousLap k).ker:=by
  ext p
  unfold Harmonic
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  change flatLaplacian (p:P)=0 ↔ homogeneousLap k p=0
  constructor
  · intro h;exact Subtype.ext h
  · intro h;exact congrArg Subtype.val h

theorem rank_add(k:ℕ):
    Module.finrank ℂ (Harmonic (k+2))+(k+3).choose 3=(k+5).choose 3:=by
  letI:=shell_finite (k+2)
  have h:=(homogeneousLap k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (homogeneousLap_surjective k),finrank_top,shell_rank,shell_rank,
    ←harmonic_eq_ker,show k+2+3=k+5 by omega] at h
  omega

private lemma degree_zero_constant (p:P)(h:p.IsHomogeneous 0):p=C (p.coeff 0):=by
  rw [←totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at h
  exact h

lemma lap_zero_lowDegree (l:ℕ)(h:l≤1)(p:Shell l):flatLaplacian (p:P)=0:=by
  have e:l=0∨l=1:=by omega
  rcases e with rfl|rfl
  · rw [degree_zero_constant p.val p.property]
    simp [flatLaplacian,pderiv_C]
  · unfold flatLaplacian
    apply sum_eq_zero
    intro i hi
    have hd:(pderiv i (p:P)).IsHomogeneous 0:=by simpa using p.property.pderiv (i:=i)
    rw [degree_zero_constant _ hd,pderiv_C]

theorem low_harmonic_full {l:ℕ}(h:l≤1):Harmonic l=⊤:=by
  ext p
  simp only [Harmonic,LinearMap.mem_ker,Submodule.mem_top,iff_true]
  exact lap_zero_lowDegree l h p

theorem choose3(k:ℕ):((k+3).choose 3:ℚ)=((k:ℚ)+1)*(k+2)*(k+3)/6:=by
  have h:=Nat.ascFactorial_eq_factorial_mul_choose k 3
  have e:=congrArg (fun n:ℕ=>(n:ℚ)) h
  norm_num [Nat.ascFactorial_succ,Nat.factorial] at e
  push_cast at e
  linarith

theorem angular_multiplicity (l:ℕ):Module.finrank ℂ (Harmonic l)=(l+1)^2:=by
  rcases l with _|l
  · rw [low_harmonic_full (by decide),finrank_top,shell_rank]
    decide
  · rcases l with _|k
    · rw [low_harmonic_full (by decide),finrank_top,shell_rank]
      decide
    · have h:=congrArg (fun n:ℕ=>(n:ℚ)) (rank_add k)
      push_cast at h
      rw [show k+5=k+2+3 by omega,choose3,choose3] at h
      push_cast at h
      have e:(Module.finrank ℂ (Harmonic (k+2)):ℚ)=((k:ℚ)+3)^2:=by linarith [h]
      exact_mod_cast e

theorem angular_casimir (l:ℕ)(p:Harmonic l):
    sphereCasimir p.val.val=(l:P)*((l:P)+2)*p.val.val:=by
  have h:flatLaplacian p.val.val=0:=p.property
  rw [sphereCasimir_harmonic_homogeneous l _ h p.val.property]
  simp only [Fintype.card_fin,Nat.cast_ofNat]
  ring

#print axioms homogeneousLap_surjective
#print axioms angular_multiplicity
#print axioms angular_casimir
end AdS5CFT4.Moduli.GlobalKG.Angular
