import AdS5CFT4.Moduli.D3UniformShellOptical
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Genuine localized finite-center D3 throat optical obstruction,
not obtained by extrapolating the radial angular average. For any
future causal differentiable curve in the actual positive multicentre
metric, inverse distance to any particular charged centre has a
derivative bounded by boundary time. Thus approaching a localized
center needs infinite external time even for arbitrary transverse
bending, unlike the continuous-shell radial optical depth.
No claim about the entire quantum spectrum or dynamical stability. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell
open Real Set Filter Causal
open scoped Topology BigOperators

def centerPotential(Q:ℝ)(P y:D3Transverse):ℝ:=sqrt Q/‖y-P‖
def centerPotentialD(Q:ℝ)(P y dy:D3Transverse):ℝ:=
  -sqrt Q*inner ℝ (y-P) dy/‖y-P‖^3

theorem actual_distance_jet (P:D3Transverse){y:ℝ→D3Transverse}{dy:D3Transverse}{s:ℝ}
    (h:HasDerivAt y dy s)(reg:y s≠P):
    HasDerivAt (fun t ↦ ‖y t-P‖) (inner ℝ (y s-P) dy/‖y s-P‖) s:=by
  have p:=norm_pos_iff.mpr (sub_ne_zero.mpr reg)
  have D:=(h.sub_const P).norm_sq.sqrt (pow_ne_zero 2 p.ne')
  convert D using 1
  · funext t;exact (sqrt_sq (norm_nonneg _)).symm
  · rw [sqrt_sq p.le]
    field_simp [p.ne']

theorem actual_centerPotential_jet (Q:ℝ)(P:D3Transverse){y:ℝ→D3Transverse}{dy:D3Transverse}{s:ℝ}
    (h:HasDerivAt y dy s)(reg:y s≠P):
    HasDerivAt (fun t ↦ centerPotential Q P (y t)) (centerPotentialD Q P (y s) dy) s:=by
  have p:=norm_pos_iff.mpr (sub_ne_zero.mpr reg)
  apply ((hasDerivAt_const s (sqrt Q)).div (actual_distance_jet P h reg) p.ne').congr_deriv
  unfold centerPotentialD
  field_simp [p.ne'] <;>ring

theorem center_potential_slope_bound {Q:ℝ}(Qp:0<Q)(P y dy:D3Transverse)(reg:y≠P):
    |centerPotentialD Q P y dy|≤(sqrt Q/‖y-P‖^2)*‖dy‖:=by
  have p:=norm_pos_iff.mpr (sub_ne_zero.mpr reg)
  have Qs:=sqrt_pos.2 Qp
  unfold centerPotentialD
  rw [abs_div,abs_mul,abs_neg,abs_of_pos Qs,abs_of_pos (pow_pos p 3)]
  have H:=abs_real_inner_le_norm (y-P) dy
  calc
    _≤sqrt Q*(‖y-P‖*‖dy‖)/‖y-P‖^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H Qs.le) (pow_nonneg p.le _)
    _=_:=by field_simp [p.ne'] <;>ring

theorem true_source_lower {N:ℕ}{hInf:ℝ}(hi:0≤hInf)
    (P:Fin N→D3Transverse)(Q:Fin N→ℝ)(Qp:∀j,0<Q j)
    (y:D3Transverse)(j:Fin N):
    Q j/‖y-P j‖^4≤multiWarp hInf P Q y:=by
  unfold multiWarp
  have U:Q j/‖y-P j‖^4≤∑i,Q i/‖y-P i‖^4 :=
    Finset.single_le_sum (fun i _ ↦ div_nonneg (Qp i).le (pow_nonneg (norm_nonneg _) _))
      (Finset.mem_univ j)
  exact U.trans (le_add_of_nonneg_left hi)

theorem local_optical_bound {N:ℕ}(Np:0<N){hInf:ℝ}(hi:0≤hInf)
    (P:Fin N→D3Transverse)(Q:Fin N→ℝ)(Qp:∀j,0<Q j)
    (y dy:D3Transverse)(du:D3Parallel)(dt:ℝ)(dtp:0≤dt)
    (reg:y∉range P)(j:Fin N)
    (causal:d3MetricPair (multiWarp hInf P Q y) (fourVelocity dt du) (fourVelocity dt du) dy dy≤0):
    |centerPotentialD (Q j) (P j) y dy|≤dt:=by
  have yn:y≠P j:=fun h↦reg ⟨j,h.symm⟩
  have Hp:=multiWarp_positive Np hi P Q Qp y reg
  have H:Q j/‖y-P j‖^4≤multiWarp hInf P Q y:=true_source_lower hi P Q Qp y j
  have D:‖du‖^2+multiWarp hInf P Q y*‖dy‖^2≤dt^2:=
    (causal_metric_equiv Hp dt du dy).mp causal
  have E:((sqrt (Q j)/‖y-P j‖^2)*‖dy‖)^2≤dt^2:=by
    simp only [mul_pow,div_pow,Real.sq_sqrt (Qp j).le,←pow_mul]
    have Z:=mul_le_mul_of_nonneg_right H (sq_nonneg ‖dy‖)
    nlinarith only [D,Z,sq_nonneg ‖du‖]
  exact (center_potential_slope_bound (Qp j) _ _ _ yn).trans (le_of_sq_le_sq E dtp)

/-- Arbitrary actual future causal curve (not necessarily radial or
geodesic) on an interval in the regular finite-center metric. A center
cannot be reached in finite external time because its inverse distance
has the same precise Lipschitz bound as the available time interval. -/
theorem actual_center_delay {N:ℕ}(Np:0<N){hInf:ℝ}(hi:0≤hInf)
    (P:Fin N→D3Transverse)(Q:Fin N→ℝ)(Qp:∀j,0<Q j)
    (j:Fin N) {a b:ℝ}(ab:a≤b)
    (t dt:ℝ→ℝ)(y dy:ℝ→D3Transverse)(du:ℝ→D3Parallel)
    (ct:ContinuousOn t (Icc a b))(cy:ContinuousOn y (Icc a b))
    (jt:∀s∈Ioo a b,HasDerivAt t (dt s) s)
    (jy:∀s∈Ioo a b,HasDerivAt y (dy s) s)
    (reg:∀s∈Icc a b,y s∉range P)
    (causal:∀s∈Ioo a b,0≤dt s ∧
      d3MetricPair (multiWarp hInf P Q (y s)) (fourVelocity (dt s) (du s))
        (fourVelocity (dt s) (du s)) (dy s) (dy s)≤0):
    |centerPotential (Q j) (P j) (y b)-centerPotential (Q j) (P j) (y a)|≤t b-t a:=by
  let C (s:ℝ):ℝ:=centerPotential (Q j) (P j) (y s)
  have yn (s:ℝ)(hs:s∈Icc a b):y s≠P j:=fun h↦reg s hs ⟨j,h.symm⟩
  have cc:ContinuousOn C (Icc a b):=by
    unfold C centerPotential
    exact continuousOn_const.div ((cy.sub continuousOn_const).norm)
      (fun s hs ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (yn s hs)))
  have D (s:ℝ)(hs:s∈Ioo a b):HasDerivAt C
      (centerPotentialD (Q j) (P j) (y s) (dy s)) s:=
    actual_centerPotential_jet _ _ (jy s hs) (yn s (Ioo_subset_Icc_self hs))
  have B (s:ℝ)(hs:s∈Ioo a b):|centerPotentialD (Q j) (P j) (y s) (dy s)|≤dt s:=
    local_optical_bound Np hi P Q Qp (y s) (dy s) (du s) (dt s) (causal s hs).1
      (reg s (Ioo_subset_Icc_self hs)) j (causal s hs).2
  let F:=fun s:ℝ ↦ t s+C s
  let G:=fun s:ℝ ↦ t s-C s
  have Fmono:MonotoneOn F (Icc a b):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (ct.add cc)
    · intro s hs;rw [interior_Icc] at hs
      exact ((jt s hs).fun_add (D s hs)).differentiableAt.differentiableWithinAt
    · intro s hs;rw [interior_Icc] at hs
      have H:HasDerivAt F (dt s+centerPotentialD (Q j) (P j) (y s) (dy s)) s:=
        (jt s hs).fun_add (D s hs)
      change 0≤deriv F s
      rw [H.deriv]
      linarith [(abs_le.mp (B s hs)).1]
  have Gmono:MonotoneOn G (Icc a b):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (ct.sub cc)
    · intro s hs;rw [interior_Icc] at hs
      exact ((jt s hs).fun_sub (D s hs)).differentiableAt.differentiableWithinAt
    · intro s hs;rw [interior_Icc] at hs
      have H:HasDerivAt G (dt s-centerPotentialD (Q j) (P j) (y s) (dy s)) s:=
        (jt s hs).fun_sub (D s hs)
      change 0≤deriv G s
      rw [H.deriv]
      linarith [(abs_le.mp (B s hs)).2]
  have A:=Fmono (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  have B':=Gmono (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  change t a+C a≤t b+C b at A
  change t a-C a≤t b-C b at B'
  change |C b-C a|≤t b-t a
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Geometric divergence directly from the localized center potential,
so a sequence approaching an actual positive center cannot have a
uniformly bounded external delay if the same initial point is fixed. -/
theorem centerPotential_diverges {Q:ℝ}(Qp:0<Q)(P:D3Transverse)
    {l:Filter ℝ}{y:ℝ→D3Transverse}
    (h:Tendsto y l (𝓝 P))(reg:∀ᶠ s in l,y s≠P):
    Tendsto (fun s ↦ centerPotential Q P (y s)) l atTop:=by
  have C:Tendsto (fun s ↦ ‖y s-P‖) l (𝓝 0):=by
    simpa using (h.sub_const P).norm
  have H:Tendsto (fun s ↦ ‖y s-P‖) l (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨C,reg.mono fun s hs ↦ norm_pos_iff.mpr (sub_ne_zero.mpr hs)⟩
  unfold centerPotential
  simpa [div_eq_mul_inv] using
    (tendsto_const_mul_atTop_of_pos (sqrt_pos.2 Qp)).mpr (tendsto_inv_nhdsGT_zero.comp H)

#print axioms actual_centerPotential_jet
#print axioms actual_center_delay
#print axioms centerPotential_diverges
end AdS5CFT4.Moduli.UniformShell
