import AdS5CFT4.Localization.BlackStringCartan
/-! # Exterior Weyl tensor, differentiated from the black membrane
The temperature and charge factors belong to the D3 background constructors,
not to the definition of the curvature tensor. -/
open Real
noncomputable section
namespace AdS5CFT4.Localization.BlackStringWeyl
open BlackStringCartan AdS5CFT4.Moduli.Black

def red (L H r : ℝ) := sqrt (lapse L H r)
def spacetimeQ (L H r : ℝ) (i : Fin 4) :=
  if i=0 then lapseD L H r/(2*red L H r) else red L H r/r
def radialQ (L H r : ℝ) (i : Fin 4) := red L H r*deriv (fun s ↦spacetimeQ L H s i) r
def exteriorScale (L H r : ℝ) (i : Fin 4) := if i=0 then 1/red L H r else L/r

theorem lapse_pos {L H r : ℝ} (hL : 0<L) (hH : 0≤H) (hr : H<r) : 0<lapse L H r := by
  have r₀ := lt_of_le_of_lt hH hr
  unfold lapse;apply div_pos _ (by positivity);apply sub_pos.2
  apply (div_lt_iff₀ (by positivity : 0<r^2)).2
  have P := pow_lt_pow_left₀ hr hH (by decide : 4≠0)
  nlinarith only [P]

theorem derivative_red {L H r : ℝ} (hL : 0<L) (hH : 0≤H) (hr : H<r) :
    HasDerivAt (red L H) (lapseD L H r/(2*red L H r)) r :=
  (lapse_derivative L H (lt_of_le_of_lt hH hr)).sqrt (lapse_pos hL hH hr).ne'

/-- The only nonzero frame bracket is [√f∂ᵣ,eᵢ]=-qᵢ eᵢ,
deduced from e₀=f⁻¹/²∂τ, eⱼ=(L/r)∂ⱼ and the actual frame derivatives. -/
theorem bracket_from_metric {L H r : ℝ} (hL : 0<L) (hH : 0≤H) (hr : H<r) (i : Fin 4) :
    red L H r * deriv (fun s ↦exteriorScale L H s i) r =
      -spacetimeQ L H r i*exteriorScale L H r i := by
  have R := derivative_red hL hH hr
  have r₀ := lt_of_le_of_lt hH hr
  have p : 0<red L H r := sqrt_pos.2 (lapse_pos hL hH hr)
  by_cases hi : i=0
  · simp only [exteriorScale,spacetimeQ,if_pos hi]
    have d := ((hasDerivAt_const r (1:ℝ)).div R p.ne').deriv
    simp only [Pi.div_def] at d;rw [d]
    field_simp [p.ne'] <;>ring
  · simp only [exteriorScale,spacetimeQ,if_neg hi]
    have d := ((hasDerivAt_const r L).div (hasDerivAt_id r) r₀.ne').deriv
    simp only [Pi.div_def,id_eq] at d;rw [d]
    field_simp [r₀.ne'] <;>ring

def X (L H r : ℝ) := H^4/(L^2*r^4)
def longitudinal : I→Prop
  | none => True
  | some i => i=0
instance (a : I) : Decidable (longitudinal a) := by cases a <;>unfold longitudinal <;>infer_instance
def weights (a b : I) : ℤ := if a=b then 0 else if longitudinal a then
  if longitudinal b then 3 else -1 else if longitudinal b then -1 else 1

theorem curv_jet {L H r : ℝ} (hL : 0<L) (hH : 0≤H) (hr : H<r) (i : Fin 4) :
    radialQ L H r i+(spacetimeQ L H r i)^2 =
      if i=0 then lapseDD L H r/2 else lapseD L H r/(2*r) := by
  have R := derivative_red hL hH hr
  have r₀ := lt_of_le_of_lt hH hr
  have p : 0<red L H r := sqrt_pos.2 (lapse_pos hL hH hr)
  by_cases hi : i=0
  · simp only [radialQ,spacetimeQ,if_pos hi]
    have d := ((lapse_second L H r₀).div (R.const_mul 2) (by positivity)).deriv
    simp only [Pi.div_def] at d;rw [d]
    field_simp [p.ne'] <;>ring
  · simp only [radialQ,spacetimeQ,if_neg hi]
    have d := (R.div (hasDerivAt_id r) r₀.ne').deriv
    simp only [Pi.div_def,id_eq] at d;rw [d]
    field_simp [p.ne',r₀.ne'] <;>ring

theorem sectional {L H r : ℝ} (hL : 0<L) (hH : 0≤H) (hr : H<r) (a b : I) :
    sectionK (spacetimeQ L H r) (radialQ L H r) a b =
      (if a=b then 0 else -(1/L^2)) + X L H r*(weights a b:ℝ) := by
  have r₀ := lt_of_le_of_lt hH hr
  have p : 0<red L H r := sqrt_pos.2 (lapse_pos hL hH hr)
  have S : (red L H r)^2=lapse L H r := sq_sqrt (lapse_pos hL hH hr).le
  cases a <;>cases b
  · simp [sectionK,weights]
  · rename_i i
    rw [sectionK,show -radialQ L H r i-(spacetimeQ L H r i)^2= -(radialQ L H r i+(spacetimeQ L H r i)^2) by ring,curv_jet hL hH hr]
    by_cases hi : i=0 <;>simp [weights,longitudinal,hi,lapseDD,lapseD,X] <;>field_simp [r₀.ne',hL.ne'] <;>ring
  · rename_i i
    rw [sectionK,show -radialQ L H r i-(spacetimeQ L H r i)^2= -(radialQ L H r i+(spacetimeQ L H r i)^2) by ring,curv_jet hL hH hr]
    by_cases hi : i=0 <;>simp [weights,longitudinal,hi,lapseDD,lapseD,X] <;>field_simp [r₀.ne',hL.ne'] <;>ring
  · rename_i i j
    by_cases hij : i=j
    · subst j;simp [sectionK,weights]
    by_cases hi : i=0 <;>by_cases hj : j=0 <;>simp_all [weights,longitudinal,sectionK,spacetimeQ,X,lapseD,lapse]
    all_goals field_simp [r₀.ne',hL.ne'] at S
    all_goals field_simp [p.ne',r₀.ne',hL.ne'] <;>first | (ring_nf;done) | linear_combination -S

#print axioms bracket_from_metric
#print axioms sectional
end AdS5CFT4.Localization.BlackStringWeyl
