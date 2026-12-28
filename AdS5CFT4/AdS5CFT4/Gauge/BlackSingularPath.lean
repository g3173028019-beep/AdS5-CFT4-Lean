import AdS5CFT4.Gauge.BlackSingularGeodesic
/-! Link the pointwise first-integral acceleration calculation
to genuine derivatives of time-dependent curve jets and the
original quaternion-frame Christoffel equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.BlackSingular
open Real Set Filter AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global
open scoped Topology BigOperators
theorem physical_derivative_rows {μ E J t:ℝ}{ρ a b c:ℝ→ℝ}{da db dc:ℝ}
    (hu:0<ρ t)(H:HasDerivAt ρ (b t) t)
    (A:HasDerivAt a da t)(B:HasDerivAt b db t)(C:HasDerivAt c dc t)
    (hE:∀ᶠ s in 𝓝 t,energy (F 1 μ (ρ s)) (a s) (b s)=E)
    (hJ:∀ᶠ s in 𝓝 t,angMom (ρ s) (c s)=J)
    (hN:∀ᶠ s in 𝓝 t,nullRow (ρ s) (F 1 μ (ρ s)) (a s) (b s) (c s)=0):
    FD 1 μ (ρ t)*b t*a t+F 1 μ (ρ t)*da-db=0 ∧
    2*ρ t*b t*c t+(ρ t)^2*dc=0 ∧
    -FD 1 μ (ρ t)*b t*(a t)^2-2*F 1 μ (ρ t)*a t*da+
      2*da*b t+2*a t*db+2*ρ t*b t*(c t)^2+2*(ρ t)^2*c t*dc=0:=by
  have f:HasDerivAt (fun s=>F 1 μ (ρ s)) (FD 1 μ (ρ t)*b t) t:=by
    have K:=(dF 1 μ hu).comp t H
    exact K
  have e:HasDerivAt (fun s=>energy (F 1 μ (ρ s)) (a s) (b s))
      (FD 1 μ (ρ t)*b t*a t+F 1 μ (ρ t)*da-db) t:=
    (f.mul A).sub B
  have e0:HasDerivAt (fun s=>energy (F 1 μ (ρ s)) (a s) (b s)) 0 t:=
    (hasDerivAt_const t E).congr_of_eventuallyEq hE
  have j:HasDerivAt (fun s=>angMom (ρ s) (c s)) (2*ρ t*b t*c t+(ρ t)^2*dc) t:=by
    apply ((H.pow 2).mul C).congr_deriv
    norm_num <;>ring
  have j0:HasDerivAt (fun s=>angMom (ρ s) (c s)) 0 t:=
    (hasDerivAt_const t J).congr_of_eventuallyEq hJ
  have n0:HasDerivAt (fun s=>nullRow (ρ s) (F 1 μ (ρ s)) (a s) (b s) (c s)) 0 t:=
    (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hN
  have n:HasDerivAt (fun s=>nullRow (ρ s) (F 1 μ (ρ s)) (a s) (b s) (c s))
      (-FD 1 μ (ρ t)*b t*(a t)^2-2*F 1 μ (ρ t)*a t*da+
      2*da*b t+2*a t*db+2*ρ t*b t*(c t)^2+2*(ρ t)^2*c t*dc) t:=by
    have K:=((f.neg.mul (A.pow 2)).add ((A.mul B).const_mul 2)).add ((H.pow 2).mul (C.pow 2))
    have eq:(fun y=>((fun y=>-(F 1 μ (ρ y))) * a^2) y+2*(a*b) y+(ρ^2*c^2) y)=
        fun y=>nullRow (ρ y) (F 1 μ (ρ y)) (a y) (b y) (c y):=by
      funext y
      simp [nullRow,Pi.mul_apply,Pi.pow_apply]
      ring
    rw [←eq]
    apply K.congr_deriv
    simp [Pi.mul_apply,Pi.pow_apply] <;>ring
  exact ⟨e.unique e0,j.unique j0,n.unique n0⟩

theorem actual_EF_geodesic {μ E J t:ℝ}{ρ a b c:ℝ→ℝ}{da db dc:ℝ}
    (hu:0<ρ t)(hb:b t≠0)(H:HasDerivAt ρ (b t) t)
    (A:HasDerivAt a da t)(B:HasDerivAt b db t)(C:HasDerivAt c dc t)
    (hE:∀ᶠ s in 𝓝 t,energy (F 1 μ (ρ s)) (a s) (b s)=E)
    (hJ:∀ᶠ s in 𝓝 t,angMom (ρ s) (c s)=J)
    (hN:∀ᶠ s in 𝓝 t,nullRow (ρ s) (F 1 μ (ρ s)) (a s) (b s) (c s)=0)
    (k:Ix):
    tangent da db dc k+sum5 (fun i=>sum5 (fun j=>
      roundConnection (F 1 μ) (ρ t) k i j*tangent (a t) (b t) (c t) i*tangent (a t) (b t) (c t) j))=0:=by
  obtain ⟨e,j,n⟩:=physical_derivative_rows hu H A B C hE hJ hN
  obtain ⟨V,R,X⟩:=actual_acceleration_rows hu hb e j n
  simp only [round_components hu (dF 1 μ hu)]
  rcases k with (_|_|i)
  all_goals try fin_cases i
  all_goals simp [tangent,sum5,Fin.sum_univ_three,symbols,angular,AdS4CFT3.OneLoop.Frame.eps] <;>
      first | (linear_combination V) | (linear_combination R) | (linear_combination X)
theorem actual_interior_branch {μ J:ℝ}(hm:0<μ)(hj:J≠0)(E:ℝ):
    ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),
      F 1 μ r<0 ∧ 0<pol μ E J r ∧ inward μ E J r<0 ∧
      energy (F 1 μ r) (advRate μ E J r) (inward μ E J r)=E ∧
      angMom r (angleRate J r)=J ∧
      nullRow r (F 1 μ r) (advRate μ E J r) (inward μ E J r) (angleRate J r)=0:=by
  have C:ContinuousAt (fun r:ℝ=>r^2+r^4-μ) 0:=by fun_prop
  have P:ContinuousAt (pol μ E J) 0:=by unfold pol;fun_prop
  have p0:0<pol μ E J 0:=by simp [pol,hm,sq_pos_of_ne_zero hj]
  have B:(fun r:ℝ=>r^2+r^4-μ) 0<0:=by simpa using neg_lt_zero.mpr hm
  have Q1:∀ᶠr:ℝ in 𝓝 0,r^2+r^4-μ<0:=C.tendsto (Iio_mem_nhds B)
  have Q2:∀ᶠr:ℝ in 𝓝 0,0<pol μ E J r:=P.tendsto (Ioi_mem_nhds p0)
  have A1:∀ᶠ r:ℝ in 𝓝[>] 0,r^2+r^4-μ<0:=Q1.filter_mono nhdsWithin_le_nhds
  have A2:∀ᶠ r:ℝ in 𝓝[>] 0,0<pol μ E J r:=Q2.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),A1,A2] with r hr H K
  have hr':0<r:=hr
  have D:F 1 μ r*r^2=r^2+r^4-μ:=by unfold F;field_simp [hr'.ne'] <;>ring
  have F0:F 1 μ r<0:=by
    have Z:F 1 μ r*r^2<0:=D ▸ H
    exact (mul_neg_iff.mp Z).resolve_left (by rintro ⟨_,h⟩;exact (sq_nonneg r).not_gt h) |>.1
  have W:inward μ E J r<0:=by
    unfold inward
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sqrt_pos.mpr K)) (sq_pos_of_pos hr')
  exact ⟨F0,K,W,actual_inward_integrals hr' K F0.ne⟩
#print axioms actual_interior_branch
#print axioms physical_derivative_rows
#print axioms actual_EF_geodesic
end AdS5CFT4.Gauge.BlackSingular
