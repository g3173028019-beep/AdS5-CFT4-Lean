import AdS5CFT4.SUSY.CurvedWeylPath
/-! The independent curved c-anomaly: exact Weyl-squared
combination is invariant under the checked Weyl Schouten
increment. Derive the four-dimensional cancellation from
the actual signed mixed contractions and the wedge norm,
then read the real metric determinant and inverse factors.
This complements (does not repeat) the Euler-a WZ term. -/
noncomputable section
open Matrix Real BigOperators MeasureTheory
open scoped Interval
namespace AdS5CFT4.SUSY.CurvedWeyl
open AdS5CFT4.Moduli.CoulombDilaton AdS5CFT4.Gauge.IIBLinear
local notation "M" => Matrix Ix Ix ℝ
def WeylSq(R:R4):ℝ:=
 inn4 R R-2*inn2 (Matrix.of (ric4 R)) (Matrix.of (ric4 R))+
 (box (Matrix.of (ric4 R)))^2/3
theorem actual_WeylSq_invariant(R:R4)(A:M)(sym:∀i j,A i j=A j i)
 (h1:∀k i a b,R k i a b= -R i k a b)(h2:∀k i a b,R k i a b= -R k i b a):
 WeylSq (fun k i a b=>R k i a b+WedgeS A k i a b)=WeylSq R:=by
 have Q:Matrix.of (ric4 (WedgeS A))=RicS A:=by apply Matrix.ext;exact actual_ric_wedge A
 have H:Matrix.of (ric4 (fun k i a b=>R k i a b+WedgeS A k i a b))=
   Matrix.of (ric4 R)+RicS A:=by
  apply Matrix.ext
  intro i j
  rw [←Q]
  exact congrFun (congrFun (actual_ric_add R (WedgeS A)) i) j
 have X:inn4 R (WedgeS A)=4*inn2 (Matrix.of (ric4 R)) A:=actual_cross_wedge R A h1 h2
 unfold WeylSq
 rw [inn4_expand,H,inn2_expand,box_add,X,inn2_ricS (Matrix.of (ric4 R)) A,ricS_trace,
  norm_wedge,norm2 (RicS A),true_wedge_norm_identity A sym]
 ring
def physicalWeylDensity(g:Metric)(x:Vec):ℝ:=
 sqrt (-(g x).det)*(riemSqAt g x-2*ricSqAt g x+(scalarAt g x)^2/3)
theorem actual_frame_WeylDensity(g:Metric)(x:Vec){s:ℝ}(hs:0<s)(H:g x=s • η)
 (R:R4)(hd:∀k i a b,down g x k i a b=s*R k i a b)
 (hr:∀i j,ric g x i j=ric4 R i j):
 physicalWeylDensity g x=WeylSq R:=by
 unfold physicalWeylDensity WeylSq
 rw [actual_frame_volume g x H,actual_frame_riemNorm g x hs H R hd,
  actual_frame_ricNorm g x hs H R hr,actual_frame_scalar g x hs H R hr]
 field_simp [hs.ne'] <;>ring
theorem actual_base_WeylDensity(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η):
 physicalWeylDensity g x=WeylSq (lowerRiemann (metricSecond g x)):=by
 apply actual_frame_WeylDensity g x (s:=1) (by norm_num) (by simpa using base)
 · intro k i a b
   simpa using down_normal g hg hg2 x normal base k i a b
 · exact actual_normal_ric g hg hg2 x normal base
theorem actual_curved_WeylDensity(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(u:Scalar4)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η)
 (sym:∀a b i j,metricSecond g x a b i j=metricSecond g x a b j i)
 (mixed:∀a b i j,metricSecond g x a b i j=metricSecond g x b a i j):
 physicalWeylDensity (weylMetric g u) x=physicalWeylDensity g x:=by
 have A:physicalWeylDensity (weylMetric g u) x=
  WeylSq (fun k i a b=>lowerRiemann (metricSecond g x) k i a b+WedgeS (schouten u x) k i a b):=by
  apply actual_frame_WeylDensity _ x (s:=c u x) (by unfold c;positivity) (by simp [weylMetric,c,base])
  · exact actual_curved_weyl_down g hg hg2 u x normal base
  · exact actual_weyl_ric g hg hg2 u x normal base
 rw [A,actual_WeylSq_invariant _ _ (schouten_sym u x) (Riemann_first_anti _ sym mixed) (Riemann_last_anti _),
  actual_base_WeylDensity g hg hg2 x normal base]
/-- The c-anomaly path is exactly constant; the same actual
measure produces τ W² with no extra compensator gradient. -/
theorem actual_c_path_integral(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(T:Scalar4)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η)
 (sym:∀a b i j,metricSecond g x a b i j=metricSecond g x a b j i)
 (mixed:∀a b i j,metricSecond g x a b i j=metricSecond g x b a i j):
 (∫t in (0:ℝ)..1,T.field x*physicalWeylDensity (weylMetric g (scalarScale (-t) T)) x)=
 T.field x*physicalWeylDensity g x:=by
 simp_rw [actual_curved_WeylDensity g hg hg2 _ x normal base sym mixed]
 simp
#print axioms actual_WeylSq_invariant
#print axioms actual_curved_WeylDensity
#print axioms actual_c_path_integral
end AdS5CFT4.SUSY.CurvedWeyl
