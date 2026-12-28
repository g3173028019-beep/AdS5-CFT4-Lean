import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-! A real chart for S5 near the high-R-charge geodesic. Keep all
four transverse Cartesian coordinates, not an assumed flat patch.
Its round surface Gram determinant is exactly one. -/
noncomputable section
namespace AdS5CFT4.Protected.PenroseSphere
open Matrix Finset Real
abbrev V:=Fin 4→ℝ
def dot(x y:V):ℝ:=∑i,x i*y i
def radial (x:V):ℝ:=1-dot x x
def chart(x:V)(φ:ℝ):Fin 2⊕Fin 4→ℝ:=
 Sum.elim ![sqrt (radial x)*cos φ,sqrt (radial x)*sin φ] x
def jet(x v:V)(φ b:ℝ):Fin 2⊕Fin 4→ℝ:=
 Sum.elim ![-dot x v/sqrt (radial x)*cos φ-sqrt (radial x)*sin φ*b,
     -dot x v/sqrt (radial x)*sin φ+sqrt (radial x)*cos φ*b] v

theorem sphere(x:V)(φ:ℝ)(H:0<radial x):
 ∑i,chart x φ i^2=1:=by
 rw [Fintype.sum_sum_type]
 simp only [chart,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one]
 simp only [mul_pow,sq_sqrt H.le]
 rw [show radial x*cos φ^2+radial x*sin φ^2=radial x by rw [←mul_add,cos_sq_add_sin_sq,mul_one]]
 simp only [radial,dot,pow_two];ring

theorem actual_dir(x v:V)(φ b:ℝ)(H:0<radial x)(i:Fin 2⊕Fin 4):
 HasDerivAt (fun t:ℝ=>chart (fun j=>x j+t*v j) (φ+t*b) i) (jet x v φ b i) 0:=by
 have hx(j:Fin 4):HasDerivAt (fun t:ℝ=>x j+t*v j) (v j) 0:=by
   simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v j)).const_add (x j)
 have hs:HasDerivAt (fun t:ℝ=>radial (fun j=>x j+t*v j)) (-2*dot x v) 0:=by
   have K:=HasDerivAt.fun_sum (u:=univ) (fun j _=>(hx j).mul (hx j))
   convert K.const_sub 1 using 1 <;>simp [radial,dot,mul_comm,←sum_add_distrib,mul_sum] <;>ring
 have hr:HasDerivAt (fun t:ℝ=>sqrt (radial (fun j=>x j+t*v j))) (-dot x v/sqrt (radial x)) 0:=by
   have HH:radial (fun j=>x j+0*v j)≠0:=by simpa using H.ne'
   have R:=hs.sqrt HH
   simp only [zero_mul,add_zero] at R
   rw [show -2*dot x v/(2*sqrt (radial x))= -dot x v/sqrt (radial x) by ring] at R
   exact R
 have hφ:HasDerivAt (fun t:ℝ=>φ+t*b) b 0:=by
   simpa using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add φ
 have hc:=hφ.cos
 have hd:=hφ.sin
 cases i with
 | inl a=>
   fin_cases a
   · have R:=hr.mul hc
     simp only [zero_mul,add_zero] at R
     change HasDerivAt (fun t=>sqrt (radial (fun j=>x j+t*v j))*cos (φ+t*b))
       (-dot x v/sqrt (radial x)*cos φ+sqrt (radial x)*(-sin φ*b)) 0 at R
     change HasDerivAt (fun t=>sqrt (radial (fun j=>x j+t*v j))*cos (φ+t*b)) _ 0
     convert R using 1
     simp [jet];ring
   · have R:=hr.mul hd
     simp only [zero_mul,add_zero] at R
     change HasDerivAt (fun t=>sqrt (radial (fun j=>x j+t*v j))*sin (φ+t*b))
       (-dot x v/sqrt (radial x)*sin φ+sqrt (radial x)*(cos φ*b)) 0 at R
     change HasDerivAt (fun t=>sqrt (radial (fun j=>x j+t*v j))*sin (φ+t*b)) _ 0
     convert R using 1
     simp [jet];ring
 | inr j=>exact hx j

theorem true_gram(x v w:V)(φ b c:ℝ)(H:0<radial x):
 ∑i,jet x v φ b i * jet x w φ c i=dot v w+radial x*b*c+dot x v*dot x w/radial x:=by
 rw [Fintype.sum_sum_type]
 simp only [jet,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one]
 have K:sqrt (radial x)^2=radial x:=sq_sqrt H.le
 have S:sqrt (radial x)≠0:=(sqrt_pos.mpr H).ne'
 change _+dot v w=_
 have T:cos φ^2+sin φ^2=1:=cos_sq_add_sin_sq φ
 have R:(((-dot x v/sqrt (radial x))*cos φ-sqrt (radial x)*sin φ*b)*
   ((-dot x w/sqrt (radial x))*cos φ-sqrt (radial x)*sin φ*c)+
   ((-dot x v/sqrt (radial x))*sin φ+sqrt (radial x)*cos φ*b)*
   ((-dot x w/sqrt (radial x))*sin φ+sqrt (radial x)*cos φ*c))=
   ((dot x v*dot x w)/(sqrt (radial x)^2)+sqrt (radial x)^2*b*c)*(cos φ^2+sin φ^2):=by
     ring
 rw [R,T,mul_one,K]
 ring

#print axioms sphere
#print axioms actual_dir
#print axioms true_gram
end AdS5CFT4.Protected.PenroseSphere
