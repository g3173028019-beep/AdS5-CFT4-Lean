import AdS5CFT4.Protected.StringPoleS8Moments
import AdS5CFT4.Protected.StringPoleS8Zonal

/-! Actual S8 inner products of the normalized zonal harmonics.
The vector-indexed polynomial expansions are only algebraic
readouts of the original sphere integral, using its measured
moments; they do not define a substitute measure. -/
noncomputable section
namespace AdS5CFT4.Protected.StringPole
open MeasureTheory Real Finset
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure)

def sphereArea:ℝ:=32*π^4/105
def meanRead(u:Ambient9)(f:ℝ→ℝ):ℝ:=(∫ω:Sphere8,f (cosCoord u ω) ∂sphere8Measure)/sphereArea
def coeffRead{m:ℕ}(c:Fin m→ℝ)(x:ℝ):ℝ:=∑j:Fin m,c j*x^(2*j.val)

theorem measured_coeffs{m:ℕ}(u:Ambient9)(hu:‖u‖=1)(c:Fin m→ℝ):
 meanRead u (coeffRead c)=∑j:Fin m,c j*(105/momentDen j.val):=by
 unfold meanRead coeffRead
 rw [integral_finsetSum]
 · simp_rw [integral_const_mul]
   rw [Finset.sum_div]
   apply sum_congr rfl
   intro j _
   try change c j*sphereMoment u j.val/sphereArea=_
   rw [mul_div_assoc]
   exact congrArg (fun x:ℝ=>c j*x) (normalized_even_moment u hu j.val)
 · intro j _
   exact (sphere_even_integrable u hu j.val).const_mul _

def p0(x:ℝ):ℝ:=1

lemma gram00(u:Ambient9)(hu:‖u‖=1):meanRead u (fun x=>p0 x*p0 x)=1:=by
 have E:(fun x=>p0 x*p0 x)=coeffRead ![1]:=by funext x; simp [p0,coeffRead,Fin.sum_univ_succ]
 rw [E,measured_coeffs u hu]
 norm_num [momentDen,Fin.sum_univ_succ]
lemma gram02(u:Ambient9)(hu:‖u‖=1):meanRead u (fun x=>p0 x*p2 x)=0:=by
 have E:(fun x=>p0 x*p2 x)=coeffRead ![-1/8,9/8]:=by
  funext x;simp [p0,p2,coeffRead,Fin.sum_univ_succ];ring
 rw [E,measured_coeffs u hu]
 norm_num [momentDen,Fin.sum_univ_succ]
lemma gram04(u:Ambient9)(hu:‖u‖=1):meanRead u (fun x=>p0 x*p4 x)=0:=by
 have E:(fun x=>p0 x*p4 x)=coeffRead ![3/80,-66/80,143/80]:=by
  funext x;simp [p0,p4,coeffRead,Fin.sum_univ_succ];ring
 rw [E,measured_coeffs u hu]
 norm_num [momentDen,Fin.sum_univ_succ]
lemma gram22(u:Ambient9)(hu:‖u‖=1):meanRead u (fun x=>p2 x*p2 x)=1/44:=by
 have E:(fun x=>p2 x*p2 x)=coeffRead ![1/64,-18/64,81/64]:=by
  funext x;simp [p2,coeffRead,Fin.sum_univ_succ];ring
 rw [E,measured_coeffs u hu]
 norm_num [momentDen,Fin.sum_univ_succ]
lemma gram24(u:Ambient9)(hu:‖u‖=1):meanRead u (fun x=>p2 x*p4 x)=0:=by
 have E:(fun x=>p2 x*p4 x)=coeffRead ![-3/640,93/640,-737/640,1287/640]:=by
  funext x;simp [p2,p4,coeffRead,Fin.sum_univ_succ];ring
 rw [E,measured_coeffs u hu]
 norm_num [momentDen,Fin.sum_univ_succ]
lemma gram44(u:Ambient9)(hu:‖u‖=1):meanRead u (fun x=>p4 x*p4 x)=1/450:=by
 have E:(fun x=>p4 x*p4 x)=coeffRead ![9/6400,-396/6400,5214/6400,-18876/6400,20449/6400]:=by
  funext x;simp [p4,coeffRead,Fin.sum_univ_succ];ring
 rw [E,measured_coeffs u hu]
 norm_num [momentDen,Fin.sum_univ_succ]

/-- Measured norms agree with reciprocal dimensions of the
rank-two and rank-four scalar harmonic tensors in R9: 44 and 450. -/
theorem harmonic_measured_gram(u:Ambient9)(hu:‖u‖=1):
 meanRead u (fun x=>p0 x*p0 x)=1 ∧
 meanRead u (fun x=>p2 x*p2 x)=1/44 ∧
 meanRead u (fun x=>p4 x*p4 x)=1/450 ∧
 meanRead u (fun x=>p0 x*p2 x)=0 ∧
 meanRead u (fun x=>p0 x*p4 x)=0 ∧
 meanRead u (fun x=>p2 x*p4 x)=0:=
 ⟨gram00 u hu,gram22 u hu,gram44 u hu,gram02 u hu,gram04 u hu,gram24 u hu⟩

#print axioms measured_coeffs
#print axioms harmonic_measured_gram
end AdS5CFT4.Protected.StringPole
