import AdS5CFT4.Perturbative.SL2CyclicPrimaryLowering
import Mathlib.RingTheory.MvPolynomial.Homogeneous
/-! The actual rotated and primary polynomial constraints are
diagonal in the verified Fourier coordinates. The Fourier variables
are genuinely degree one, and their algebra automorphism preserves
homogeneity. Cyclicity selects exactly the weighted exponent sum in
ZMod L; the lowering kernel excludes the zero mode. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Cyclic
open Complex Finset MvPolynomial AddChar Finsupp
open scoped ZMod
set_option backward.isDefEq.respectTransparency false
variable (L:ℕ) [NeZero L]

def weight(e:ZMod L→₀ℕ):ZMod L:=e.sum (fun k v=>v•k)
theorem sum_character_pow {s:Finset (ZMod L)}(e:ZMod L→₀ℕ):
    ZMod.stdAddChar (∑k∈s,e k•k)=∏k∈s,(ZMod.stdAddChar k)^(e k):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert k s M ih=>
    rw [sum_insert M,prod_insert M,map_add_eq_mul,map_nsmul_eq_pow,ih]

theorem scaled_power (k:ZMod L)(n:ℕ):
    (ZMod.stdAddChar k • (X k:SitePoly L))^n=
    (ZMod.stdAddChar k)^n • (X k:SitePoly L)^n:=smul_pow _ _ _
theorem phase_monomial(e:ZMod L→₀ℕ)(c:ℂ):
    phaseScale L (monomial e c)=ZMod.stdAddChar (weight L e) • monomial e c:=by
  unfold phaseScale
  rw [MvPolynomial.aeval_monomial,monomial_eq]
  change C c*(e.prod fun k n=>(ZMod.stdAddChar k • (X k:SitePoly L))^n)=_
  simp_rw [Finsupp.prod,scaled_power L]
  rw [Finset.prod_smul]
  unfold weight Finsupp.sum
  rw [←sum_character_pow L,mul_smul_comm]

theorem phase_coeff(f:SitePoly L)(e:ZMod L→₀ℕ):
    (phaseScale L f).coeff e=ZMod.stdAddChar (weight L e)*f.coeff e:=by
  induction f using MvPolynomial.induction_on' with
  | add f g F G=>rw [map_add,MvPolynomial.coeff_add,F,G,MvPolynomial.coeff_add,mul_add]
  | monomial d c=>
    rw [phase_monomial,MvPolynomial.coeff_smul,smul_eq_mul,coeff_monomial]
    by_cases H:e=d
    · subst d
      simp [coeff_monomial]
    · simp [coeff_monomial,H,Ne.symm H]

theorem phase_support_iff(f:SitePoly L):phaseScale L f=f ↔
    ∀e:ZMod L→₀ℕ,f.coeff e≠0→weight L e=0:=by
  constructor
  · intro H e E
    have S:=phase_coeff L f e
    rw [H] at S
    have Z:ZMod.stdAddChar (weight L e)=1:=by
      apply mul_right_cancel₀ E
      simpa only [one_mul] using S.symm
    have J:ZMod.stdAddChar (weight L e)=ZMod.stdAddChar (0:ZMod L):=by rw [map_zero_eq_one,Z]
    exact ZMod.injective_stdAddChar J
  · intro H
    ext e
    rw [phase_coeff]
    by_cases E:f.coeff e=0
    · rw [E,mul_zero]
    · rw [H e E,map_zero_eq_one,one_mul]

theorem primary_support_iff(f:SitePoly L):pderiv (0:ZMod L) f=0↔
    ∀e:ZMod L→₀ℕ,f.coeff e≠0→e 0=0:=by
  constructor
  · intro H e E
    by_contra N
    have M:(single (0:ZMod L) 1:ZMod L→₀ℕ)≤e:=by
      intro i
      by_cases K:i=0
      · subst i;simp;omega
      · simp [Finsupp.single_eq_of_ne K]
    have J:=coeff_pderiv (i:=0) f (e-single 0 1)
    rw [H,MvPolynomial.coeff_zero,tsub_add_cancel_of_le M] at J
    let m : ZMod L→₀ℕ:=e-single 0 1
    have A:((m 0:ℕ):ℂ)+1≠0:=by
      exact_mod_cast (Nat.succ_ne_zero (m 0))
    exact (mul_ne_zero E A) J.symm
  · intro H
    ext e
    rw [coeff_pderiv,MvPolynomial.coeff_zero]
    have E:f.coeff (e+single 0 1)=0:=by
      by_contra N
      have J:=H _ N
      simp at J
    rw [E,zero_mul]
    rfl

theorem mode_homogeneous(k:ZMod L):(modeVar L k).IsHomogeneous 1:=by
  unfold modeVar
  rw [ZMod.dft_apply]
  apply IsHomogeneous.sum
  intro j _
  rw [←MvPolynomial.C_mul']
  exact (isHomogeneous_X ℂ j).C_mul _
theorem inverse_homogeneous(k:ZMod L):(inverseVar L k).IsHomogeneous 1:=by
  unfold inverseVar
  rw [ZMod.invDFT_apply,←MvPolynomial.C_mul']
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.sum
  intro j _
  rw [←MvPolynomial.C_mul']
  exact (isHomogeneous_X ℂ j).C_mul _
theorem homogeneous_aeval_linear {f:SitePoly L}{n:ℕ}(F:f.IsHomogeneous n)
    (g:ZMod L→SitePoly L)(G:∀k,(g k).IsHomogeneous 1):
    (MvPolynomial.aeval g f).IsHomogeneous n:=by
  rw [MvPolynomial.aeval_def]
  have E:=F.eval₂ (algebraMap ℂ (SitePoly L)) g (fun r=>by
    rw [MvPolynomial.algebraMap_eq]
    exact isHomogeneous_C _ _) G
  simpa only [one_mul] using E

theorem mode_homogeneity_iff (f:SitePoly L)(n:ℕ):
    (toModes L f).IsHomogeneous n↔f.IsHomogeneous n:=by
  constructor
  · intro H
    have E:=homogeneous_aeval_linear L H (inverseVar L) (inverse_homogeneous L)
    change (fromModes L (toModes L f)).IsHomogeneous n at E
    have F:=DFunLike.congr_fun (inverse_mode_hom L) f
    change fromModes L (toModes L f)=f at F
    rwa [F] at E
  · intro H;exact homogeneous_aeval_linear L H (modeVar L) (mode_homogeneous L)
end AdS5CFT4.Perturbative.SL2.Cyclic
#print axioms AdS5CFT4.Perturbative.SL2.Cyclic.phase_support_iff
#print axioms AdS5CFT4.Perturbative.SL2.Cyclic.primary_support_iff
#print axioms AdS5CFT4.Perturbative.SL2.Cyclic.mode_homogeneity_iff
