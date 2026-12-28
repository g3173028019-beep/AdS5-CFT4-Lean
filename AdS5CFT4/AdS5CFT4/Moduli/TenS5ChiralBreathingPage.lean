import AdS5CFT4.Moduli.TenS5ChiralTTBackreaction
import AdS5CFT4.Moduli.TenS5LightTensorCanonicalSource
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
noncomputable section
namespace AdS5CFT4.Moduli.ChiralBreathingPage
open Finset Matrix Polynomial
open AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralTTBackreaction (metricRead actual_inverse_read)
open AdS5CFT4.Protected.RoundFive (mean real6 mean_sum mean_smul)
open AdS5CFT4.Protected.HopfAmbient (actual_real_second coord_cont mean_add_ground mean_const)
open scoped BigOperators Matrix Polynomial ComplexConjugate
/-- BHS 1506.01385v2 Eqs5.1–2 physical F5=4 Fhat5 (16fold kinetic weight).
 Actual symmetric F5=dC4+(B∧F−C∧H)/2. At τ=i,
 Ω=α−iβ, ω=ι_yΩ, C=Re(φω), B=−Im(φω). d_int B=3* C,
 d_int C=−3* B, standard exterior/Hodge top-pair rule and compact
 S5 Stokes are geometric inputs. -/
def Cform(x q:ℝ)(y:Vec)(i j:Axis):ℝ:=x*wr y i j-q*wi y i j
def Bform(x q:ℝ)(y:Vec)(i j:Axis):ℝ:= -(q*wr y i j+x*wi y i j)
def pair(A B:Axis→Axis→ℝ):ℝ:=(∑i:Axis,∑j:Axis,A i j*B i j)/2
def norm2(A:Axis→Axis→ℝ):ℝ:=pair A A
lemma actual_Cnorm(x q:ℝ)(y:Vec):norm2 (Cform x q y)=x^2*(y 0^2+y 1^2+y 2^2)+q^2*(y 3^2+y 4^2+y 5^2):=by
 norm_num [norm2,pair,Cform,wr,wi,CR,CI,eps,delta,Fin.sum_univ_succ] <;>ring
lemma actual_Bnorm(x q:ℝ)(y:Vec):norm2 (Bform x q y)=q^2*(y 0^2+y 1^2+y 2^2)+x^2*(y 3^2+y 4^2+y 5^2):=by
 have E:Bform x q y=Cform (-q) x y:=by funext i j;unfold Bform Cform;ring
 rw [E,actual_Cnorm];ring
lemma actual_total_norm(x q:ℝ)(y:Vec)(hy:(∑i:Axis,y i^2)=1):norm2 (Cform x q y)+norm2 (Bform x q y)=x^2+q^2:=by
 rw [actual_Cnorm,actual_Bnorm];norm_num [Fin.sum_univ_succ] at hy;linear_combination (x^2+q^2)*hy
lemma actual_pair_scale(k:ℝ)(A:Axis→Axis→ℝ):pair A (fun i j=>k*A i j)=k*norm2 A:=by
 unfold pair norm2
 have E:(∑i:Axis,∑j:Axis,A i j*(k*A i j))=k*(∑i:Axis,∑j:Axis,A i j*A i j):=by
   simp_rw [mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
 rw [E];unfold pair;ring
def symmetricCS(x q:ℝ)(y:Vec):ℝ:=(pair (Bform x q y) (fun i j=> -3*Bform x q y i j)-pair (Cform x q y) (fun i j=>3*Cform x q y i j))/2
lemma actual_symmetric_CS(x q:ℝ)(y:Vec)(hy:(∑i:Axis,y i^2)=1):symmetricCS x q y= -3/2*(x^2+q^2):=by
 unfold symmetricCS;rw [actual_pair_scale,actual_pair_scale];linear_combination -3/2*actual_total_norm x q y hy
abbrev Sphere:=AdS5CFT4.Protected.RoundFive.S
def yOf(a:Sphere):Vec:=fun i=>(real6 a i).re
lemma real_coord(a:Sphere)(i:Axis):((yOf a i:ℝ):ℂ)=real6 a i:=by fin_cases i <;>simp [yOf,real6]
def measuredC(x q:ℝ)(a:Sphere):ℂ:=∑i:Axis,(if i.val<3 then ((x^2:ℝ):ℂ) else ((q^2:ℝ):ℂ))*(real6 a i*real6 a i)
lemma actual_measured_binding(x q:ℝ)(a:Sphere):measuredC x q a=(norm2 (Cform x q (yOf a)):ℂ):=by
 rw [actual_Cnorm];unfold measuredC;norm_num [Fin.sum_univ_succ];push_cast;simp_rw [real_coord];ring
lemma measured_cont(x q:ℝ):Continuous (measuredC x q):=by
 unfold measuredC;exact continuous_finsetSum _ fun i _=>continuous_const.mul ((coord_cont i).mul (coord_cont i))
lemma actual_meanC(x q:ℝ):mean (measuredC x q)=((x^2+q^2:ℝ):ℂ)/2:=by
 let f(i:Axis)(a:Sphere):ℂ:=(if i.val<3 then ((x^2:ℝ):ℂ) else ((q^2:ℝ):ℂ))*(real6 a i*real6 a i)
 have H:mean (fun a=>∑i:Axis,f i a)=∑i:Axis,mean (f i):=mean_sum Finset.univ f (fun i _=>continuous_const.mul ((coord_cont i).mul (coord_cont i)))
 change mean (fun a=>∑i:Axis,f i a)= _
 rw [H];unfold f;simp_rw [mean_smul,actual_real_second]
 norm_num [Fin.sum_univ_succ] <;>push_cast <;>ring
def pageAt(x q:ℝ)(a:Sphere):ℂ:=((4-3/2*(x^2+q^2):ℝ):ℂ)+3*measuredC x q a
lemma actual_Page_mean(x q:ℝ):mean (pageAt x q)=4:=by
 let A:ℂ:=((4-3/2*(x^2+q^2):ℝ):ℂ)
 have H:=mean_add_ground (fun _:Sphere=>A) (fun a:Sphere=>(3:ℂ)*measuredC x q a) continuous_const (continuous_const.mul (measured_cont x q))
 change mean (fun a:Sphere=>A+3*measuredC x q a)=4
 rw [H,mean_const,mean_smul,actual_meanC];unfold A;push_cast;ring
abbrev M5:=Matrix (Fin 5) (Fin 5) ℝ
def deltaPath(h:M5)(t:ℝ):ℝ:=Real.sqrt ((1+t•h).det)
lemma actual_detJet(h:M5):HasDerivAt (fun t:ℝ=>(1+t•h).det) h.trace 0:=by
 let P0:ℝ[X]:=(det (1+(X:ℝ[X])•h.map Polynomial.C)).divX.divX
 have D:HasDerivAt (fun t:ℝ=>P0.eval t*t^2) 0 0:=by simpa using (P0.hasDerivAt (0:ℝ)).fun_mul ((hasDerivAt_id' (0:ℝ)).fun_pow 2)
 have U:HasDerivAt (fun t:ℝ=>1+h.trace*t) h.trace 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).const_mul h.trace).const_add 1
 convert U.fun_add D using 1
 · funext t;exact Matrix.det_one_add_smul t h
 · ring
lemma actual_deltaJet(h:M5):HasDerivAt (deltaPath h) (h.trace/2) 0:=by
 unfold deltaPath;apply ((actual_detJet h).sqrt (by simp)).congr_deriv;simp
lemma actual_warpJet(h:M5):HasDerivAt (fun t=>(deltaPath h t)^(2/3:ℝ)) (h.trace/3) 0:=by
 have D:(deltaPath h 0)≠0:=by simp [deltaPath]
 apply ((actual_deltaJet h).rpow_const (Or.inl D)).congr_deriv
 simp [deltaPath];ring
lemma actual_metric_trace(x q:ℝ)(y:Vec)(hy:(∑i:Axis,y i^2)=1):(∑i:Axis,metricRead x q y i i)=x^2+q^2:=by
 simp_rw [actual_inverse_read,←mul_sum];rw [actual_trace,hy];ring
theorem actual_trace_constraint(x q:ℝ)(y:Vec)(hy:(∑i:Axis,y i^2)=1)(h:M5)
 (jet:-h.trace=(5/3)*h.trace+∑i:Axis,metricRead x q y i i):
 h.trace= -3*(x^2+q^2)/8 ∧ h.trace/10= -3*(x^2+q^2)/80 ∧ h.trace/2= -3*(x^2+q^2)/16:=by
 rw [actual_metric_trace x q y hy] at jet
 refine ⟨by linarith,by linarith,by linarith⟩
lemma actual_C4_SL2_trace(a b c da db dc:ℝ)(D:a*dc+c*da-2*b*db=0):
 ((!![a,b;b,c]:Matrix (Fin 2) (Fin 2) ℝ)*!![dc,-db;-db,da]).trace=0:=by
 norm_num [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two];linarith
#print axioms actual_Cnorm
#print axioms actual_Bnorm
#print axioms actual_total_norm
#print axioms actual_symmetric_CS
#print axioms actual_measured_binding
#print axioms actual_meanC
#print axioms actual_Page_mean
#print axioms actual_detJet
#print axioms actual_deltaJet
#print axioms actual_warpJet
#print axioms actual_metric_trace
#print axioms actual_trace_constraint
#print axioms actual_C4_SL2_trace
end AdS5CFT4.Moduli.ChiralBreathingPage
