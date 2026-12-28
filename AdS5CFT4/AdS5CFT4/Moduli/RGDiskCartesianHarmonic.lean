import AdS5CFT4.Moduli.RGDiskHarmonicST
import AdS5CFT4.Moduli.D3Harmonic
/-! The actual Cartesian six-dimensional Green potential outside
the disk plane. Derivatives through the two squared radii use the
physical 2+4 coordinates, retaining every mixed Hessian component.
The previous radial Laplacian is now the trace of the original
Cartesian Hessian, not an assumed radial equation. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.Harmonic
open Real Set Filter AdS5CFT4.Moduli
open scoped Topology BigOperators
def S2(y:D3Transverse):ℝ:=y 0^2+y 1^2
def T4(y:D3Transverse):ℝ:=y 2^2+y 3^2+y 4^2+y 5^2
def line(y:D3Transverse)(i:Fin 6)(t:ℝ):D3Transverse:=y+t•transverseAxis i
def plane(i:Fin 6):Prop:=i.1<2
instance (i:Fin 6):Decidable (plane i):=inferInstanceAs (Decidable (i.1<2))
theorem coord_line(y:D3Transverse)(j i:Fin 6)(t:ℝ):
    line y j t i=y i+t*(if i=j then 1 else 0):=rfl
theorem line_zero(y:D3Transverse)(i:Fin 6):line y i 0=y:=by unfold line;simp
theorem Sline(y:D3Transverse)(i:Fin 6)(t:ℝ):
    S2 (line y i t)=S2 y+(if plane i then 2*t*y i+t^2 else 0):=by
  fin_cases i <;>norm_num [S2,plane,coord_line,Fin.ext_iff]
  · change (y 0+t)^2+y 1^2=y 0^2+y 1^2+(2*t*y 0+t^2)
    ring
  · change y 0^2+(y 1+t)^2=y 0^2+y 1^2+(2*t*y 1+t^2)
    ring
theorem Tline(y:D3Transverse)(i:Fin 6)(t:ℝ):
    T4 (line y i t)=T4 y+(if plane i then 0 else 2*t*y i+t^2):=by
  fin_cases i <;>norm_num [T4,plane,coord_line,Fin.ext_iff]
  · change (y 2+t)^2+y 3^2+y 4^2+y 5^2=y 2^2+y 3^2+y 4^2+y 5^2+(2*t*y 2+t^2)
    ring
  · change y 2^2+(y 3+t)^2+y 4^2+y 5^2=y 2^2+y 3^2+y 4^2+y 5^2+(2*t*y 3+t^2)
    ring
  · change y 2^2+y 3^2+(y 4+t)^2+y 5^2=y 2^2+y 3^2+y 4^2+y 5^2+(2*t*y 4+t^2)
    ring
  · change y 2^2+y 3^2+y 4^2+(y 5+t)^2=y 2^2+y 3^2+y 4^2+y 5^2+(2*t*y 5+t^2)
    ring
theorem directional {F:ℝ→ℝ→ℝ}{y:D3Transverse}{fs ft:ℝ}
    (hS:HasDerivAt (fun s=>F s (T4 y)) fs (S2 y))
    (hT:HasDerivAt (F (S2 y)) ft (T4 y))(i:Fin 6):
    HasDerivAt (fun t=>F (S2 (line y i t)) (T4 (line y i t))) (2*y i*(if plane i then fs else ft)) 0:=by
  by_cases h:plane i
  · simp_rw [Sline,Tline,if_pos h,add_zero]
    have d:HasDerivAt (fun t:ℝ=>S2 y+(2*t*y i+t^2)) (2*y i) 0:=by
      apply (((((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (y i)).add ((hasDerivAt_id (0:ℝ)).pow 2)).const_add (S2 y)).congr_deriv
      simp
    apply (hS.comp_of_eq 0 d (by simp)).congr_deriv
    ring
  · simp_rw [Sline,Tline,if_neg h,add_zero]
    have d:HasDerivAt (fun t:ℝ=>T4 y+(2*t*y i+t^2)) (2*y i) 0:=by
      apply (((((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (y i)).add ((hasDerivAt_id (0:ℝ)).pow 2)).const_add (T4 y)).congr_deriv
      simp
    apply (hT.comp_of_eq 0 d (by simp)).congr_deriv
    ring
def Hcart(A:ℝ)(y:D3Transverse):ℝ:=H A (S2 y) (T4 y)
def Hgrad(A:ℝ)(y:D3Transverse)(i:Fin 6):ℝ:=
    2*y i*(if plane i then HS A (S2 y) (T4 y) else HT A (S2 y) (T4 y))
def Hhess(A:ℝ)(y:D3Transverse)(i j:Fin 6):ℝ:=
    (if i=j then 2*(if plane i then HS A (S2 y) (T4 y) else HT A (S2 y) (T4 y)) else 0)+
      4*y i*y j*(if plane i then
        if plane j then HSS A (S2 y) (T4 y) else HST A (S2 y) (T4 y)
      else if plane j then HST A (S2 y) (T4 y) else HTT A (S2 y) (T4 y))
theorem H_jet {A:ℝ}{y:D3Transverse}(Ap:0<A)(Tp:0<T4 y)(i:Fin 6):
    HasDerivAt (fun s=>Hcart A (line y i s)) (Hgrad A y i) 0:=
  directional (derivative_S Ap Tp) (derivative_T Ap Tp) i
theorem gradient_jet {A:ℝ}{y:D3Transverse}(Ap:0<A)(Tp:0<T4 y)(i j:Fin 6):
    HasDerivAt (fun s=>Hgrad A (line y j s) i) (Hhess A y i j) 0:=by
  have d:HasDerivAt (fun s=>2*line y j s i) (2*(if i=j then 1 else 0)) 0:=by
    simp_rw [coord_line]
    apply ((((hasDerivAt_id (0:ℝ)).mul_const (if i=j then 1 else 0)).const_add (y i)).const_mul 2).congr_deriv;simp
  unfold Hgrad Hhess
  by_cases h:plane i
  · simp_rw [if_pos h]
    apply (d.fun_mul (directional (derivative_SS Ap Tp) (derivative_ST Ap Tp) j)).congr_deriv
    simp [line_zero,coord_line];split_ifs <;>ring
  · simp_rw [if_neg h]
    apply (d.fun_mul (directional (derivative_TS Ap Tp) (derivative_TT Ap Tp) j)).congr_deriv
    simp [line_zero,coord_line];split_ifs <;>ring
theorem actual_hess_symm(A:ℝ)(y:D3Transverse)(i j:Fin 6):Hhess A y i j=Hhess A y j i:=by
  unfold Hhess;by_cases h:i=j
  · subst j;rfl
  · by_cases hi:plane i <;>by_cases hj:plane j <;>simp only [h,Ne.symm h,hi,hj,ite_true,ite_false,zero_add] <;>ring
theorem actual_hess_trace {A:ℝ}{y:D3Transverse}(Ap:0<A)(Tp:0<T4 y):(∑i:Fin 6,Hhess A y i i)=0:=by
  have e:(∑i:Fin 6,Hhess A y i i)=4*S2 y*HSS A (S2 y) (T4 y)+4*HS A (S2 y) (T4 y)+
      4*T4 y*HTT A (S2 y) (T4 y)+8*HT A (S2 y) (T4 y):=by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change Hhess A y 0 0+(Hhess A y 1 1+(Hhess A y 2 2+(Hhess A y 3 3+(Hhess A y 4 4+Hhess A y 5 5))))=_
    norm_num [Hhess,plane,S2,T4];ring
  rw [e,radial_laplacian Ap Tp]
theorem Hcart_disk {a:ℝ}{y:D3Transverse}(ap:0<a)(Tp:0<T4 y):
    Hcart (a^2) y=diskGreen a (sqrt (S2 y)) (sqrt (T4 y)):=by
  have eS:0≤S2 y:=by unfold S2;positivity
  rw [disk_formula ap (sqrt_nonneg _) (sqrt_pos.2 Tp)]
  rw [sq_sqrt eS,sq_sqrt Tp.le];rfl
#print axioms directional
#print axioms H_jet
#print axioms gradient_jet
#print axioms actual_hess_trace
#print axioms Hcart_disk
end AdS5CFT4.Moduli.RGWall.Disk.Harmonic
