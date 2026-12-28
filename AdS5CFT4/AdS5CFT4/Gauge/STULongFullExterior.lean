import AdS5CFT4.Gauge.STULongFullBand
/-! Genuine global exterior solution (h,∞) of the physical
fifteen-state unequal-charge ODE. Each finite band uses a
convergent Dyson solution; equality on overlaps follows from
the actual physical uniqueness theorem, so the glued solution
has the original ordinary derivative at every exterior point. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
def exLower(h r0 r:ℝ):ℝ:=(h+min r0 r)/2
def exUpper(r0 r:ℝ):ℝ:=max r0 r+1
theorem ex_band{h r0 r:ℝ}(H:h<r0)(R:h<r):
    h<exLower h r0 r∧r0∈Ioo (exLower h r0 r) (exUpper r0 r)∧
      r∈Ioo (exLower h r0 r) (exUpper r0 r):=by
  have m:h<min r0 r:=lt_min H R
  have m0:min r0 r≤r0:=min_le_left ..
  have m1:min r0 r≤r:=min_le_right ..
  have M0:r0≤max r0 r:=le_max_left ..
  have M1:r≤max r0 r:=le_max_right ..
  unfold exLower exUpper
  exact ⟨by linarith,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
theorem actual_full_exterior_evolution{Q:Charge}{h r0:ℝ}(hp:0<h)(hr0:h<r0)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:s.re≠0){k:ℝ}(hk:k≠0)(a:State15):
    ∃y:ℝ→State15,y r0=a∧∀ r:ℝ, h < r →HasDerivAt y (physSlope Q h qp s (k:ℂ) (r,y r)) r:=by
  classical
  have B(r:ℝ)(hr:h<r):∃y:ℝ→State15,y r0=a∧
      ∀x∈Ioo (exLower h r0 r) (exUpper r0 r),HasDerivAt y (physSlope Q h qp s (k:ℂ) (x,y x)) x:=
    actual_full_band_evolution hp (ex_band hr0 hr).1 qp temp hs hk (ex_band hr0 hr).2.1 a
  let u(r:ℝ)(hr:h<r):ℝ→State15:=(B r hr).choose
  have U(r:ℝ)(hr:h<r):u r hr r0=a∧
      ∀x∈Ioo (exLower h r0 r) (exUpper r0 r),HasDerivAt (u r hr) (physSlope Q h qp s (k:ℂ) (x,u r hr x)) x:=
    (B r hr).choose_spec
  let y:=fun r=>if hr:h<r then u r hr r else 0
  have Y(r:ℝ)(hr:h<r):y r=u r hr r:=dif_pos hr
  refine ⟨y,by rw [Y r0 hr0,(U r0 hr0).1],?_⟩
  intro r hr
  let f:=u r hr
  let l:=exLower h r0 r
  let b:=exUpper r0 r
  have F:=U r hr
  have R:r∈Ioo l b:=(ex_band hr0 hr).2.2
  have L:h<l:=(ex_band hr0 hr).1
  have E:∀ᶠ x in 𝓝 r,y x=f x:=by
    filter_upwards [isOpen_Ioo.mem_nhds R] with x X
    have hx:h<x:=L.trans X.1
    let g:=u x hx
    let L2:=max l (exLower h r0 x)
    let B2:=min b (exUpper r0 x)
    have R0:r0∈Ioo L2 B2:=by
      have E1:=(ex_band hr0 hr).2.1
      have E2:=(ex_band hr0 hx).2.1
      exact ⟨max_lt E1.1 E2.1,lt_min E1.2 E2.2⟩
    have X0:x∈Ioo L2 B2:=⟨max_lt X.1 (ex_band hr0 hx).2.2.1,lt_min X.2 (ex_band hr0 hx).2.2.2⟩
    have J1:∀t∈Ioo L2 B2,HasDerivAt f (physSlope Q h qp s (k:ℂ) (t,f t)) t:=by
      intro t ht
      exact F.2 t ⟨(le_max_left ..).trans_lt ht.1,ht.2.trans_le (min_le_left ..)⟩
    have J2:∀t∈Ioo L2 B2,HasDerivAt g (physSlope Q h qp s (k:ℂ) (t,g t)) t:=by
      intro t ht
      exact (U x hx).2 t ⟨(le_max_right ..).trans_lt ht.1,ht.2.trans_le (min_le_right ..)⟩
    have EQ:=actual_compact_unique hp (L.trans_le (le_max_left ..)) qp temp s k hk hs R0 f g J1 J2
      (F.1.trans (U x hx).1.symm)
    rw [Y x hx]
    exact (EQ X0).symm
  have D:=F.2 r R
  rw [←Y r hr] at D
  exact D.congr_of_eventuallyEq E
theorem actual_full_exterior_unique{Q:Charge}{h r0:ℝ}(hp:0<h)(hr0:h<r0)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:s.re≠0){k:ℝ}(hk:k≠0)
    (f g:ℝ→State15)(F:∀ r:ℝ, h < r →HasDerivAt f (physSlope Q h qp s (k:ℂ) (r,f r)) r)
    (G:∀ r:ℝ, h < r →HasDerivAt g (physSlope Q h qp s (k:ℂ) (r,g r)) r)(E:f r0=g r0):
    EqOn f g (Ioi h):=by
  intro r R
  have B:=ex_band hr0 R
  exact actual_compact_unique hp B.1 qp temp s k hk hs B.2.1 f g
    (fun t ht=>F t (B.1.trans ht.1)) (fun t ht=>G t (B.1.trans ht.1)) E B.2.2
#print axioms actual_full_exterior_evolution
#print axioms actual_full_exterior_unique
end AdS5CFT4.Gauge.STULongDual
