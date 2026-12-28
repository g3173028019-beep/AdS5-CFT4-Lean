import AdS5CFT4.SUSY.CurvedWeylConnection
import AdS5CFT4.Moduli.D3DilatonRiemannNorm
/-! Actual arbitrary curved normal-point Riemann transformation.
The original curved metric Riemann is read from its actual
second-coordinate jet; the independently checked flat Weyl
increment is added to it, not substituted for it. -/
noncomputable section
open Matrix Real BigOperators
namespace AdS5CFT4.SUSY.CurvedWeyl
open AdS5CFT4.Moduli.CoulombDilaton AdS5CFT4.Gauge.IIBLinear
local notation "M" => Matrix Ix Ix ℝ
abbrev R4:=Ix→Ix→Ix→Ix→ℝ
def up(g:Metric)(x:Vec)(k i a b:Ix):ℝ:=
 actualGammaPart g x a k b i-actualGammaPart g x b k a i+
 ∑p:Ix,(actualGamma g x k a p*actualGamma g x p b i-
        actualGamma g x k b p*actualGamma g x p a i)
def down(g:Metric)(x:Vec)(k i a b:Ix):ℝ:=∑p:Ix,g x k p*up g x p i a b
def ric(g:Metric)(x:Vec)(i j:Ix):ℝ:=∑k:Ix,up g x k i k j
def ric4(R:R4)(i j:Ix):ℝ:=∑k:Ix,sign k*R k i k j
lemma base_up(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η)(k i a b:Ix):
 up g x k i a b=normalRiemann η (metricSecond g x) k i a b:=by
 have hn:(g x).det≠0:=by rw [base,det_eta];norm_num
 unfold up actualGamma
 simp_rw [actual_coordinate_gamma_part g x _ _ _ _ (hg x _) hn (hg2 x _),normal,base,gamma_zero,
  zero_mul,sub_self,Finset.sum_const_zero,add_zero]
 simp only [normalRiemann,normalC,gammaPart,gammaVariation,low_zero,mul_zero,zero_add]
 rfl
lemma signed_normalRiemann(E:DDMat Ix)(k i a b:Ix):
 sign k*normalRiemann η E k i a b=lowerRiemann E k i a b:=by
 rw [Riemann_raised,eta_inverse,Finset.sum_eq_single k]
 · simp [η,←mul_assoc,←pow_two,sign_sq]
 · intro p _ H
   simp [η,Matrix.diagonal_apply,Ne.symm H]
 · simp
lemma down_normal(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η)(k i a b:Ix):
 down g x k i a b=lowerRiemann (metricSecond g x) k i a b:=by
 unfold down
 rw [base,Finset.sum_eq_single k]
 · simpa [η,base_up g hg hg2 x normal base] using signed_normalRiemann (metricSecond g x) k i a b
 · intro p _ h
   simp [η,Matrix.diagonal_apply,Ne.symm h]
 · simp
theorem signed_curved_up(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(u:Scalar4)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η)(k i a b:Ix):
 sign k*up (weylMetric g u) x k i a b=
 lowerRiemann (metricSecond g x) k i a b+WedgeS (schouten u x) k i a b:=by
 unfold up
 simp_rw [actual_curved_gammaPart g hg hg2 u x normal base,actual_curved_gamma g hg u x normal base]
 have A:=signed_normalRiemann (metricSecond g x) k i a b
 unfold normalRiemann at A
 have B:=algebra_Riemann_decomp (u.d x) (u.h x) (u.sym x) k i a b
 have C:WedgeS (schouten u x) k i a b=SchoutenWedge (u.d x) (u.h x) k i a b:=rfl
 rw [C,Finset.sum_sub_distrib]
 linear_combination A+B
theorem actual_curved_weyl_down(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(u:Scalar4)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η)(k i a b:Ix):
 down (weylMetric g u) x k i a b=
 c u x*(lowerRiemann (metricSecond g x) k i a b+WedgeS (schouten u x) k i a b):=by
 unfold down
 rw [show weylMetric g u x=c u x • η by simp [weylMetric,c,base],Finset.sum_eq_single k]
 · simp only [Matrix.smul_apply,smul_eq_mul,η,Matrix.diagonal_apply,↓reduceIte,mul_assoc]
   rw [signed_curved_up g hg hg2 u x normal base]
 · intro p _ hn
   simp [η,Matrix.diagonal_apply,Ne.symm hn]
 · simp
theorem actual_normal_ric(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η)(i j:Ix):
 ric g x i j=ric4 (lowerRiemann (metricSecond g x)) i j:=by
 unfold ric ric4
 apply Finset.sum_congr rfl
 intro k _
 rw [base_up g hg hg2 x normal base,Riemann_raised,eta_inverse,Finset.sum_eq_single k]
 · simp [η]
 · intro p _ H;simp [η,Matrix.diagonal_apply,Ne.symm H]
 · simp
theorem actual_weyl_ric(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(u:Scalar4)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η)(i j:Ix):
 ric (weylMetric g u) x i j=ric4
  (fun k l a b=>lowerRiemann (metricSecond g x) k l a b+WedgeS (schouten u x) k l a b) i j:=by
 unfold ric ric4
 apply Finset.sum_congr rfl
 intro k _
 change up (weylMetric g u) x k i k j=sign k*(lowerRiemann (metricSecond g x) k i k j+WedgeS (schouten u x) k i k j)
 rw [←signed_curved_up g hg hg2 u x normal base k i k j]
 rw [←mul_assoc,←pow_two,sign_sq,one_mul]
#print axioms down_normal
#print axioms actual_curved_weyl_down
#print axioms actual_normal_ric
#print axioms actual_weyl_ric
end AdS5CFT4.SUSY.CurvedWeyl
