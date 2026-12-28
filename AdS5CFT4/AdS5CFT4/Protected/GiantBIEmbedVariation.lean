import AdS5CFT4.Protected.GiantBIRegularEmbed

/-! First normal variation of the actual positive D3 DBI plus
regular RR WZ pullback, at the maximum and with arbitrary fixed
Abelian F. The earlier actual derivative of every regular
metric component is zero. This suffices for the determinant
with arbitrary F, not merely second-order small gauge fields.
With constant axiodilaton and no pulled-back B₂,C₂, the gauge
field is an independent worldvolume variable. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantBI.Embed
open Real Matrix Finset
open GiantFluct
open AdS5CFT4.Localization.MaximalGiantCartesian
open AdS5CFT4.Localization.MaximalGiantLimit
open scoped Classical

def fullGaugeMetric(k:NormalJets)(u:V4)(v:Fin 4→V4)(F:Matrix (Fin 4) (Fin 4) ℝ)(s:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
 fun i j=>fullMetric k u v s i j+F i j

lemma actual_fullGaugeMetric_first(k:NormalJets)(u:V4)(v:Fin 4→V4)(F:Matrix (Fin 4) (Fin 4) ℝ)(i j:Fin 4):
 HasDerivAt (fun s=>fullGaugeMetric k u v F s i j) 0 0:=
 (fullMetric_first k u v i j).add_const (F i j)

lemma det_first(k:NormalJets)(u:V4)(v:Fin 4→V4)(F:Matrix (Fin 4) (Fin 4) ℝ):
 HasDerivAt (fun s=>(fullGaugeMetric k u v F s).det) 0 0:=by
 have D(p:Equiv.Perm (Fin 4)): HasDerivAt (fun s=>∏i:Fin 4,fullGaugeMetric k u v F s (p i) i) 0 0:=by
  have H:=HasDerivAt.fun_finsetProd (u:=univ) (fun i _=>actual_fullGaugeMetric_first k u v F (p i) i)
  simpa only [smul_zero,sum_const_zero] using H
 have H:=HasDerivAt.sum (u:=univ) (fun p _=>(D p).const_mul (((p.sign:ℤ):ℝ)))
 convert H using 1
 · funext s;exact Matrix.det_apply' _
 · simp

def fullRegularWZ(k:NormalJets)(s:ℝ):ℝ:=
 regularWZ (s*k.x) (s*k.y) (s*k.dx 0) (s*k.dy 0)+adsScaledWedge k.ads s

theorem WZ_first(k:NormalJets):HasDerivAt (fullRegularWZ k) 0 0:=by
 have H:(fun s=>fullRegularWZ k s)=fun s=>-(2-s^2*square k.x k.y)*(s^2*angular k.x k.y (k.dx 0) (k.dy 0))+s^4*adsWedge k.ads:=by
  funext s
  rw [fullRegularWZ,actual_ads_WZ_scaling]
  unfold regularWZ square angular
  ring
 change HasDerivAt (fun s=>fullRegularWZ k s) 0 0
 rw [H]
 have A:=((jet_const 2).first.sub (jet_eps2 (square k.x k.y)).first).neg
 have B:=(jet_eps2 (angular k.x k.y (k.dx 0) (k.dy 0))).first
 have C:=(jet_eps4 (adsWedge k.ads)).first
 convert (A.mul B).add C using 1 <;>simp [jconst]

def probeAction(k:NormalJets)(u:V4)(v:Fin 4→V4)(F:Matrix (Fin 4) (Fin 4) ℝ)(s:ℝ):ℝ:=
 fullRegularWZ k s-sqrt (-(fullGaugeMetric k u v F s).det)

theorem no_transverse_DBIsource(k:NormalJets)(u:V4)(v:Fin 4→V4)(F:Matrix (Fin 4) (Fin 4) ℝ)
 (P:0< -(fullGaugeMetric k u v F 0).det):
 HasDerivAt (probeAction k u v F) 0 0:=by
 have D:=(det_first k u v F).neg
 have H:=D.sqrt (by simpa using P.ne')
 convert (WZ_first k).sub H using 1
 · rfl
 · simp

/-- The actual nonlinear physical Hopf branch is in the domain of
the arbitrary-F regular normal variation theorem. The worldvolume
round frame has its true orthonormal Gram, including v₀=0. -/
theorem hopf_no_normal_source(k:NormalJets)(u:V4)(v:Fin 4→V4)(V:∀i j,dot4 (v i) (v j)=gi i j)(a p:ℝ):
 HasDerivAt (probeAction k u v (fun i j=>fieldStrength (axis (velocity a p)) (axis (-2*a)) i j)) 0 0:=by
 apply no_transverse_DBIsource
 have H:fullGaugeMetric k u v (fun i j=>fieldStrength (axis (velocity a p)) (axis (-2*a)) i j) 0=fieldMatrix a (velocity a p):=by
  ext i j
  change fullMetric k u v 0 i j+fieldStrength _ _ i j=_
  rw [fullMetric_base k u v V]
  rfl
 rw [H,determinant_read,←rad_axis]
 exact actual_electric_branch a p

#print axioms det_first
#print axioms no_transverse_DBIsource
#print axioms hopf_no_normal_source
end AdS5CFT4.Protected.GiantBI.Embed
