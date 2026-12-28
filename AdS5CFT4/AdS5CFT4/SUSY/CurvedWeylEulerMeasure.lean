import AdS5CFT4.SUSY.CurvedWeylEulerAlgebra
/-! Actual signed Euler density at a normal Lorentz coordinate
point of a curved metric and on its conformal path. In this
chart both the base and rescaled metric are diagonal at the
chosen point; the literal measured inverse has no off-diagonal
entries there. Hence the following diagonal contractions are
the complete Riemann/Ricci norms at those points, not a
truncation of a general off-diagonal metric. -/
noncomputable section
open Matrix Real BigOperators Finset
namespace AdS5CFT4.SUSY.CurvedWeyl
open AdS5CFT4.Moduli.CoulombDilaton AdS5CFT4.Gauge.IIBLinear
def riemSqAt(g:Metric)(x:Vec):ℝ:=
 ∑k:Ix,∑i:Ix,∑a:Ix,∑b:Ix,
  (g x)⁻¹ k k*(g x)⁻¹ i i*(g x)⁻¹ a a*(g x)⁻¹ b b*(down g x k i a b)^2
def ricSqAt(g:Metric)(x:Vec):ℝ:=
 ∑i:Ix,∑j:Ix,(g x)⁻¹ i i*(g x)⁻¹ j j*(ric g x i j)^2
def scalarAt(g:Metric)(x:Vec):ℝ:=∑i:Ix,(g x)⁻¹ i i*ric g x i i
def physicalDensity(g:Metric)(x:Vec):ℝ:=
 sqrt (-(g x).det)*(riemSqAt g x-4*ricSqAt g x+(scalarAt g x)^2)
lemma actual_diagonal_inverse(g:Metric)(x:Vec){s:ℝ}(hs:0<s)(H:g x=s • η)(i j:Ix):
 (g x)⁻¹ i j=if i=j then s⁻¹*sign i else 0:=by
 rw [H,scale_eta_inverse hs.ne']
 by_cases h:i=j <;>simp [η,h]
lemma actual_frame_volume(g:Metric)(x:Vec){s:ℝ}(H:g x=s • η):
 sqrt (-(g x).det)=s^2:=by
 rw [H,Matrix.det_smul,det_eta,Fintype.card_fin]
 simp only [mul_neg,mul_one,neg_neg]
 rw [show s^4=(s^2)^2 by ring,Real.sqrt_sq (sq_nonneg s)]
lemma actual_frame_riemNorm(g:Metric)(x:Vec){s:ℝ}(hs:0<s)(H:g x=s • η)
 (R:R4)(hd:∀k i a b,down g x k i a b=s*R k i a b):
 riemSqAt g x=s⁻¹^2*inn4 R R:=by
 unfold riemSqAt inn4
 simp only [actual_diagonal_inverse g x hs H,↓reduceIte,hd]
 simp only [Finset.mul_sum]
 apply sum_congr rfl;intro k _
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro a _
 apply sum_congr rfl;intro b _
 field_simp [hs.ne']
lemma actual_frame_ricNorm(g:Metric)(x:Vec){s:ℝ}(hs:0<s)(H:g x=s • η)
 (R:R4)(hr:∀i j,ric g x i j=ric4 R i j):
 ricSqAt g x=s⁻¹^2*inn2 (Matrix.of (ric4 R)) (Matrix.of (ric4 R)):=by
 unfold ricSqAt inn2
 simp only [actual_diagonal_inverse g x hs H,↓reduceIte,hr,Finset.mul_sum,Matrix.of_apply]
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro j _
 ring
lemma actual_frame_scalar(g:Metric)(x:Vec){s:ℝ}(hs:0<s)(H:g x=s • η)
 (R:R4)(hr:∀i j,ric g x i j=ric4 R i j):
 scalarAt g x=s⁻¹*box (Matrix.of (ric4 R)):=by
 unfold scalarAt box
 simp only [actual_diagonal_inverse g x hs H,↓reduceIte,hr,Finset.mul_sum,Matrix.of_apply]
 apply sum_congr rfl;intro i _
 ring
theorem actual_frame_density(g:Metric)(x:Vec){s:ℝ}(hs:0<s)(H:g x=s • η)
 (R:R4)(hd:∀k i a b,down g x k i a b=s*R k i a b)
 (hr:∀i j,ric g x i j=ric4 R i j):
 physicalDensity g x=Euler R:=by
 unfold physicalDensity Euler
 rw [actual_frame_volume g x H,actual_frame_riemNorm g x hs H R hd,
  actual_frame_ricNorm g x hs H R hr,actual_frame_scalar g x hs H R hr]
 field_simp [hs.ne']
theorem actual_curved_base_density(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η):
 physicalDensity g x=Euler (lowerRiemann (metricSecond g x)):=by
 apply actual_frame_density g x (s:=1) (by norm_num) (by simpa using base)
 · intro k i a b
   simpa using down_normal g hg hg2 x normal base k i a b
 · exact actual_normal_ric g hg hg2 x normal base
theorem actual_curved_scaled_density(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(u:Scalar4)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η):
 physicalDensity (weylMetric g u) x=
 Euler (fun k i a b=>lowerRiemann (metricSecond g x) k i a b+WedgeS (schouten u x) k i a b):=by
 apply actual_frame_density _ x (s:=c u x) (by unfold c;positivity) (by simp [weylMetric,c,base])
 · exact actual_curved_weyl_down g hg hg2 u x normal base
 · exact actual_weyl_ric g hg hg2 u x normal base
theorem actual_curved_Euler(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(u:Scalar4)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η)
 (sym:∀a b i j,metricSecond g x a b i j=metricSecond g x a b j i)
 (mixed:∀a b i j,metricSecond g x a b i j=metricSecond g x b a i j):
 physicalDensity (weylMetric g u) x=
 physicalDensity g x+eulerFlatDensity u x-
 8*EinsteinHess (ric g x) (schouten u x):=by
 rw [actual_curved_scaled_density g hg hg2 u x normal base,
  curved_Euler_increment _ u x (Riemann_first_anti _ sym mixed) (Riemann_last_anti _),
  ←actual_curved_base_density g hg hg2 x normal base]
 have H:(ric g x)=ric4 (lowerRiemann (metricSecond g x)):=by
  funext i j
  exact actual_normal_ric g hg hg2 x normal base i j
 rw [H]
#print axioms actual_frame_density
#print axioms actual_curved_Euler
end AdS5CFT4.SUSY.CurvedWeyl
