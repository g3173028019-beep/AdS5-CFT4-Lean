import AdS5CFT4.Moduli.MultiCenterString

/-! The six-dimensional Green kernel in the D3 ansatz. Compute honest
Cartesian derivatives along Euclidean lines, away from the source, before
using a radius-charge dictionary. No radial Laplace equation is postulated. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Filter
open scoped Topology BigOperators

def transverseSq (u : D3Transverse) : ℝ := ∑ i, (u i)^2
def transverseDot (u v : D3Transverse) : ℝ := ∑ i, u i * v i
def transverseAxis (i : Fin 6) : D3Transverse := WithLp.toLp 2 (fun j : Fin 6 ↦ if j = i then (1:ℝ) else 0)
def radialH (h C : ℝ) (u : D3Transverse) : ℝ := h + C / (transverseSq u)^2

theorem transverseSq_norm (u : D3Transverse) : transverseSq u = ‖u‖^2 :=
  (EuclideanSpace.real_norm_sq_eq u).symm

theorem transverseSq_pos {u : D3Transverse} (hu : u ≠ 0) : 0 < transverseSq u := by
  rw [transverseSq_norm]
  exact pow_pos (norm_pos_iff.mpr hu) 2

theorem dot_axis (u : D3Transverse) (i : Fin 6) : transverseDot u (transverseAxis i) = u i := by
  change (∑ j, u j * (if j = i then 1 else 0)) = u i
  simp [mul_ite]

theorem sq_line (u v : D3Transverse) (t : ℝ) :
    transverseSq (u+t • v) = transverseSq u + 2*t*transverseDot u v + t^2 * transverseSq v := by
  unfold transverseSq transverseDot
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem sq_directional (u v : D3Transverse) :
    HasDerivAt (fun t : ℝ ↦ transverseSq (u+t • v)) (2*transverseDot u v) 0 := by
  simp only [sq_line]
  have hh := ((hasDerivAt_const (0:ℝ) (transverseSq u)).add
    (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (transverseDot u v))).add
    (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (transverseSq v))
  simpa [Pi.add_def] using hh

theorem radialH_directional (h C : ℝ) {u : D3Transverse} (hu : u ≠ 0) (v : D3Transverse) :
    HasDerivAt (fun t : ℝ ↦ radialH h C (u+t • v))
      ((-4*C)*transverseDot u v/(transverseSq u)^3) 0 := by
  have hs := (transverseSq_pos hu).ne'
  have hh := (hasDerivAt_const (0:ℝ) h).add
    ((hasDerivAt_const (0:ℝ) C).div ((sq_directional u v).pow 2) (by simpa using pow_ne_zero 2 hs))
  convert hh using 1
  · rfl
  · simp only [Pi.pow_apply,zero_smul, add_zero, zero_mul,zero_add,sub_eq_neg_add,
      pow_one,Nat.cast_ofNat,neg_zero]
    field_simp
    ring

def cartesianPartial (f : D3Transverse → ℝ) (i : Fin 6) (u : D3Transverse) : ℝ :=
  deriv (fun t : ℝ ↦ f (u+t • transverseAxis i)) 0

theorem radialH_partial (h C : ℝ) {u : D3Transverse} (hu : u ≠ 0) (i : Fin 6) :
    cartesianPartial (radialH h C) i u = (-4*C)*(u i)/(transverseSq u)^3 := by
  simpa only [cartesianPartial,dot_axis] using (radialH_directional h C hu (transverseAxis i)).deriv

theorem radialH_second (h C : ℝ) {u : D3Transverse} (hu : u ≠ 0) (i : Fin 6) :
    cartesianPartial (cartesianPartial (radialH h C) i) i u =
      (-4*C)/(transverseSq u)^3 + 24*C*(u i)^2/(transverseSq u)^4 := by
  have hs := (transverseSq_pos hu).ne'
  have hh := sq_directional u (transverseAxis i)
  rw [dot_axis] at hh
  have hpoint : HasDerivAt (fun t : ℝ ↦ (u+t • transverseAxis i) i) 1 0 := by
    have e : (fun t : ℝ ↦ (u+t • transverseAxis i) i) = fun t ↦ u i + t := by
      funext t
      change u i + t * (if i=i then 1 else 0) = _
      simp
    rw [e]
    exact (hasDerivAt_id (0:ℝ)).const_add _
  have hrat := (hpoint.const_mul (-4*C)).div (hh.pow 3) (by simpa using pow_ne_zero 3 hs)
  have hc0 : ContinuousAt (fun t : ℝ ↦ u+t • transverseAxis i) 0 := by fun_prop
  have hne : ∀ᶠ t in 𝓝 (0:ℝ), u+t • transverseAxis i ≠ 0 :=
    hc0.eventually_ne (by simpa using hu)
  have heq : (fun t : ℝ ↦ cartesianPartial (radialH h C) i (u+t • transverseAxis i)) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ (-4*C)*(u+t • transverseAxis i) i/(transverseSq (u+t • transverseAxis i))^3) :=
    hne.mono fun t ht ↦ radialH_partial h C ht i
  simp only [Pi.div_def, Pi.pow_def] at hrat
  rw [cartesianPartial, heq.deriv_eq, hrat.deriv]
  simp only [zero_smul, add_zero, mul_one, pow_succ (n := 2), Nat.cast_ofNat]
  field_simp
  ring

def sixLaplacian (f : D3Transverse → ℝ) (u : D3Transverse) : ℝ :=
  ∑ i, cartesianPartial (cartesianPartial f i) i u

theorem D3_cartesian_harmonic (h C : ℝ) {u : D3Transverse} (hu : u ≠ 0) :
    sixLaplacian (radialH h C) u = 0 := by
  have hs := (transverseSq_pos hu).ne'
  have hsum : ∑ i, (u i)^2 = transverseSq u := rfl
  simp only [sixLaplacian, radialH_second h C hu, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.sum_div,
    ← Finset.mul_sum, hsum]
  field_simp
  ring

#print axioms radialH_directional
#print axioms D3_cartesian_harmonic
end AdS5CFT4.Moduli
