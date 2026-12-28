import AdS5CFT4.Localization.VacuumStripMath
import AdS5CFT4.Localization.WilsonDisk

/-! # Static rectangular Wilson contour, classical EAdS₅ string
The two long parallel lines are at spatial x=±L/2. Work per unit
Euclidean line time at fixed S⁵ position. The connected saddle consists
of two genuine profiles joining at their deepest point. Its perimeter
counterterm subtracts the proper length of each of the two lines on the
same z=ε cutoff. This is the long rectangular-contour static sector,
not a finite-time endcap or exact nonperturbative 4d Wilson-loop result. -/
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.QuarkPotential
open WilsonDisk VacuumStripMath

def staticPoint (τ x z : ℝ) : Point := ![τ,x,0,0,z]
def timeTangent : Point := ![1,0,0,0,0]
def branchTangent (p : ℝ) : Point := ![0,p,0,0,1]

theorem time_deriv (τ x z : ℝ) (i : Fin 5) :
    HasDerivAt (fun s ↦ staticPoint s x z i) (timeTangent i) τ := by
  fin_cases i <;> simp [staticPoint,timeTangent] <;> first | exact hasDerivAt_id _ | exact hasDerivAt_const _ _

theorem spatial_deriv {x : ℝ→ℝ} {p z : ℝ} (h : HasDerivAt x p z) (τ : ℝ) (i : Fin 5) :
    HasDerivAt (fun s ↦ staticPoint τ (x s) s i) (branchTangent p i) z := by
  fin_cases i <;> simp [staticPoint,branchTangent] <;> first | exact h | exact hasDerivAt_id _ | exact hasDerivAt_const _ _

theorem local_density (τ x p : ℝ) {z : ℝ} (hz : 0<z) :
    areaElement (staticPoint τ x z) timeTangent (branchTangent p) = areaDensity z p := by
  rw [induced_area hz]
  simp [areaElement,metric,staticPoint,timeTangent,branchTangent,Fin.sum_univ_succ]
  rw [show (z^2)⁻¹*((p*p+1)/z^2)=(1+p^2)/(z^2)^2 by ring,sqrt_div (by positivity),
    sqrt_sq (sq_nonneg _)]

theorem proper_line_density {z : ℝ} (hz : 0<z) (τ x : ℝ) :
    sqrt (metric (staticPoint τ x z) timeTangent timeTangent) = 1/z := by
  simp [metric,staticPoint,timeTangent,Fin.sum_univ_succ,
    Real.sqrt_sq hz.le]

def leftBranch (L Z z : ℝ) := -L/2+Z*profile (z/Z)
def rightBranch (L Z z : ℝ) := -leftBranch L Z z

theorem actual_slope {Z z : ℝ} (hz : z∈Ioo (0:ℝ) Z) (L : ℝ) :
    HasDerivAt (leftBranch L Z) (turnSlope (z/Z)) z ∧
    HasDerivAt (rightBranch L Z) (-turnSlope (z/Z)) z := by
  have hZ := hz.1.trans hz.2
  have h := (profile_derivative (show z/Z∈Ioo (0:ℝ) 1 from
    ⟨div_pos hz.1 hZ,(div_lt_one hZ).mpr hz.2⟩)).comp z ((hasDerivAt_id' z).div_const Z)
  have hl : HasDerivAt (leftBranch L Z) (turnSlope (z/Z)) z := by
    apply ((h.const_mul Z).const_add (-L/2)).congr_deriv
    field_simp [hZ.ne']
  exact ⟨hl,hl.neg⟩

/-- Actual endpoints, not only the width label attached to an integral. -/
theorem endpoint_separation {L : ℝ} (hL : 0<L) :
    leftBranch L (optimalDepth L) 0= -L/2 ∧ rightBranch L (optimalDepth L) 0=L/2 ∧
    leftBranch L (optimalDepth L) (optimalDepth L)=0 ∧ rightBranch L (optimalDepth L) (optimalDepth L)=0 := by
  have hp := profile_endpoints
  have hd := (exact_strip_min hL).1
  simp only [rightBranch,leftBranch,zero_div,hp.1,hp.2,div_self hd.ne',mul_zero,add_zero]
  have h : optimalDepth L*widthConstant=L/2 := by unfold optimalDepth;field_simp [widthConstant_pos.ne']
  rw [h];refine ⟨trivial, ?_, ?_, ?_⟩ <;> ring

/-- One regulated physical branch, with the genuine normal derivative and the
proper cutoff rim from its own metric. -/
def branchNG (x : ℝ→ℝ) (Z ε : ℝ) :=
  (∫ z in ε..Z, areaElement (staticPoint 0 (x z) z) timeTangent (branchTangent (deriv x z))) -
  sqrt (metric (staticPoint 0 (x ε) ε) timeTangent timeTangent)

theorem branch_cut_eq {x p : ℝ → ℝ} {ε Z : ℝ} (he : ε∈Ioo (0:ℝ) Z)
    (hs : ∀ z∈Ioo (0:ℝ) Z, (deriv x z)^2=(p (z/Z))^2) :
    branchNG x Z ε = physicalCut Z p ε := by
  rw [branchNG,physicalCut,proper_line_density he.1]
  congr 1
  simp only [intervalIntegral.integral_of_le he.2.le,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  have hp := he.1.trans hz.1
  change areaElement (staticPoint 0 (x z) z) timeTangent (branchTangent (deriv x z))=areaDensity z (p (z/Z))
  rw [local_density _ _ _ hp,induced_area hp,induced_area hp,hs z ⟨hp,hz.2⟩]

def regulated (T L ε : ℝ) := T*(branchNG (leftBranch L (optimalDepth L)) (optimalDepth L) ε+
                                   branchNG (rightBranch L (optimalDepth L)) (optimalDepth L) ε)

theorem classical_limit {L : ℝ} (hL : 0<L) (T : ℝ) :
    Tendsto (regulated T L) (𝓝[>] (0:ℝ)) (𝓝 (T*(-4*widthConstant^2/L))) := by
  let Z := optimalDepth L
  have hz := (exact_strip_min hL).1
  have h := physicalCut_limit hz slope_admissible
  have e : (branchArea turnSlope-1)/Z + (branchArea turnSlope-1)/Z = -4*widthConstant^2/L := by
    rw [←(exact_strip_min hL).2.2]; unfold stripArea; dsimp [Z];ring
  have H := (h.add h).const_mul T
  rw [e] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hz).filter_mono nhdsWithin_le_nhds] with ε hε hεZ
  have he : ε∈Ioo (0:ℝ) Z := ⟨hε,hεZ⟩
  change _ = T*(branchNG _ Z ε+branchNG _ Z ε)
  rw [branch_cut_eq (p:=turnSlope) he (fun z ht ↦ by rw [(actual_slope ht L).1.deriv]),
      branch_cut_eq (p:=turnSlope) he (fun z ht ↦ by rw [(actual_slope ht L).2.deriv,neg_sq])]

theorem sharp_coefficient : widthConstant^2 = 2*π^3/(Real.Gamma (1/4))^4 := by
  have c := Real.Gamma_mul_Gamma_one_sub (1/4)
  rw [show (1-(1/4):ℝ)=3/4 by norm_num,show π*(1/4)=π/4 by ring,Real.sin_pi_div_four] at c
  have h2 : sqrt 2 ^ 2 = (2:ℝ) := sq_sqrt (by norm_num)
  have hp := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/4)).ne'
  have hq := (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have r : (Real.Gamma (1/4)*Real.Gamma (3/4))^2=2*π^2 := by
    rw [c,div_pow,div_pow,h2];ring
  rw [width_gamma,div_pow,mul_pow,sq_sqrt pi_pos.le]
  field_simp [hp]
  linear_combination (norm:=ring_nf) r

/-- In the N=4 SYM convention ℓ²/α′=√λ, the classic strong-coupling
quark potential with its numeric Gamma factor, not just 1/L scaling. -/
theorem quark_antiquark_potential {L ell alphaSq lam : ℝ} (hL : 0<L)
    (dictionary : ell^2/alphaSq=√lam) :
    Tendsto (regulated (ell^2/(2*π*alphaSq)) L) (𝓝[>] (0:ℝ))
      (𝓝 (-(4*π^2)*√lam/((Real.Gamma (1/4))^4*L))) := by
  have H := classical_limit hL (ell^2/(2*π*alphaSq))
  convert H using 2
  rw [sharp_coefficient,←dictionary];field_simp [pi_ne_zero]

/-- Globality is within connected static two-branch graphical strings; Z,
the two slopes and neck need not be the symmetric extremizer a priori. -/
theorem minimum_at_fixed_width {L Z T : ℝ} (hL : 0<L) (hZ : 0<Z) (hT : 0≤T)
    {p q : ℝ→ℝ} (hp : admissible p) (hq : admissible q) (width : stripWidth Z p q=L) :
    T*(-4*widthConstant^2/L) ≤ T*stripArea Z p q :=
  mul_le_mul_of_nonneg_left (strip_global_min hZ hL hp hq width) hT

#print axioms quark_antiquark_potential
#print axioms minimum_at_fixed_width
end AdS5CFT4.Localization.QuarkPotential
