import AdS5CFT4.Perturbative.S4MirrorArcIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Actual real-axis absolute convergence of the S=4 mirror kernel
The finite singularities of the literal finite sum are null points;
the continuous filled formula equals it almost everywhere. Combine
compact continuity with the proved uniform complex-radius decay,
using an integrable Lorentzian bound on the real exterior. Thus the
source integral is a genuine Lebesgue integral, not principal value. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Real MeasureTheory Filter Set
open scoped Topology

def filled(Q:ℕ)(q:ℝ):ℂ:=if Q=1 then oneKernel q else rationalKernel Q q

theorem filled_cont {Q:ℕ}(H:0<Q):Continuous (filled Q):=by
  change Continuous (fun q:ℝ=>filled Q q)
  by_cases E:Q=1
  · subst Q
    simpa [filled] using one_cont
  · have H2:1<Q:=by omega
    simpa [filled,E] using rational_cont H2

theorem P_real_half_ae:∀ᵐ q:ℝ ∂volume,P ((q:ℂ)/2)≠0:=by
  filter_upwards [volume.ae_ne (2*aHi),volume.ae_ne (-2*aHi),
    volume.ae_ne (2*aLo),volume.ae_ne (-2*aLo)] with q A B C D
  have a:(q:ℂ)/2-(aHi:ℂ)≠0:=by
    intro K
    have E:(q:ℂ)=2*aHi:=by linear_combination 2*K
    exact A (by exact_mod_cast E)
  have b:(q:ℂ)/2+(aHi:ℂ)≠0:=by
    intro K
    have E:(q:ℂ)= -2*aHi:=by linear_combination 2*K
    exact B (by exact_mod_cast E)
  have c:(q:ℂ)/2-(aLo:ℂ)≠0:=by
    intro K
    have E:(q:ℂ)=2*aLo:=by linear_combination 2*K
    exact C (by exact_mod_cast E)
  have d:(q:ℂ)/2+(aLo:ℂ)≠0:=by
    intro K
    have E:(q:ℂ)= -2*aLo:=by linear_combination 2*K
    exact D (by exact_mod_cast E)
  rw [P_measured,Q4_factor]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero a b) c) d)

theorem raw_eq_filled_ae {Q:ℕ}(H:0<Q):(fun q:ℝ=>rawKernel Q q)=ᵐ[volume] filled Q:=by
  by_cases E:Q=1
  · subst Q
    filter_upwards [volume.ae_ne (0:ℝ),P_real_half_ae] with q N A0
    simpa [filled] using actual_regular_one N A0
  · have H2:1<Q:=by omega
    filter_upwards [volume.ae_ne (0:ℝ)] with q N
    simpa [filled,E] using actual_regular_ge2 H2 N

theorem filled_large_bound {Q:ℕ}(H:0<Q){q:ℝ}(L:2*((Q:ℝ)+3)≤|q|):
    ‖filled Q q‖≤(2:ℝ)^50*(Q:ℝ)^2/|q|^16:=by
  have Q1:1≤(Q:ℝ):=by exact_mod_cast (show 1≤Q by omega)
  have N:‖(q:ℂ)‖=|q|:=by rw [Complex.norm_real,Real.norm_eq_abs]
  have B:=rational_large_bound Q1 (q:=(q:ℂ)) (by rwa [N])
  rw [N] at B
  by_cases E:Q=1
  · subst Q
    have LL:8≤‖(q:ℂ)‖:=by rw [N];norm_num at L ⊢;exact L
    rw [filled,if_pos rfl,←one_large_eq LL]
    simpa using B
  · simpa [filled,E] using B

theorem filled_integrable {Q:ℕ}(H:0<Q):Integrable (filled Q):=by
  let b:ℝ:=2*((Q:ℝ)+3)
  let m:ℝ:=(2:ℝ)^50*(Q:ℝ)^2
  have Q1:1≤(Q:ℝ):=by exact_mod_cast (show 1≤Q by omega)
  have b1:1≤b:=by dsimp [b];linarith
  have m0:0≤m:=by dsimp [m];positivity
  have C:=filled_cont H
  have I:IntegrableOn (filled Q) (Icc (-b) b):=C.continuousOn.integrableOn_compact isCompact_Icc
  have J:IntegrableOn (filled Q) (Icc (-b) b)ᶜ:=by
    have U:IntegrableOn (fun x:ℝ=>2*m*(1+x^2)⁻¹) (Icc (-b) b)ᶜ:=
      (integrable_inv_one_add_sq.const_mul (2*m)).integrableOn
    apply U.mono' C.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Icc.compl)] with x HX
    have L:b≤|x|:=by
      by_contra! E
      exact HX (abs_le.mp E.le)
    have B:=filled_large_bound H L
    have R1:1≤|x|:=b1.trans L
    have R0:0 < |x| :=by linarith
    have S:|x|^2≤|x|^16:=pow_le_pow_right₀ R1 (by decide)
    have T:1+x^2≤2*|x|^16:=by
      have A:1≤|x|^2:=by simpa using pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) R1 2
      rw [sq_abs] at S A
      linarith
    calc
      ‖filled Q x‖≤m/|x|^16:=B
      _≤(2*m)/(1+x^2):=by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_left T m0]
      _=_:=by ring
  have V:=I.union J
  simpa only [union_compl_self,integrableOn_univ] using V

theorem raw_integrable {Q:ℕ}(H:0<Q):Integrable (fun q:ℝ=>rawKernel Q q):=
  (filled_integrable H).congr (raw_eq_filled_ae H).symm
theorem actual_integral {Q:ℕ}(H:0<Q):(∫q:ℝ,rawKernel Q q)=∫q:ℝ,filled Q q:=
  integral_congr_ae (raw_eq_filled_ae H)

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.raw_integrable
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_integral
