import AdS5CFT4.Moduli.D3Throat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Actual real dual-coordinate infinitesimal conformal action.
Use the existing D3 parallel Lorentz metric, not an assigned
weight law. The sign convention K_b(x)=2(b·x)x−x²b is source
Drummond–Henn–Korchemsky–Sokatchev arXiv:0712.1223 Eq.(50).
The anomalous quantum Ward identity itself will be physical input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullPolygonWard
open Real Finset AdS5CFT4.Moduli

abbrev Vec:=FourTangent

def dist2(x y:Vec):ℝ:=minkowski4 (x-y) (x-y)
def conformal(b x:Vec):Vec:=fun i=>2*minkowski4 b x*x i-minkowski4 x x*b i
def path(b x:Vec)(t:ℝ):Vec:=fun i=>x i+t*conformal b x i

theorem path_zero(b x:Vec):path b x 0=x:=by funext i;simp [path]
theorem dist_symm(x y:Vec):dist2 x y=dist2 y x:=by
  simp [dist2,minkowski4,Fin.sum_univ_four,Pi.sub_apply];ring

theorem dist_vel(b x y:Vec):
    (∑ i:Fin 4, (if i=0 then -1 else 1:ℝ) *
      (2*(x i-y i)*(conformal b x i-conformal b y i))) =
      2*(minkowski4 b x+minkowski4 b y)*dist2 x y:=by
  simp [dist2,conformal,minkowski4,Fin.sum_univ_four,Pi.sub_apply]
  ring

theorem dist_jet(b x y:Vec):HasDerivAt
    (fun t=>dist2 (path b x t) (path b y t))
    (2*(minkowski4 b x+minkowski4 b y)*dist2 x y) 0:=by
  have A(i:Fin 4):HasDerivAt (fun t=>path b x t i-path b y t i)
      (conformal b x i-conformal b y i) 0:=by
    have H:=((hasDerivAt_id' (0:ℝ)).mul_const (conformal b x i-conformal b y i)).const_add (x i-y i)
    convert H using 1
    · funext t;unfold path;ring
    · ring
  have B:=HasDerivAt.fun_sum (u:=univ) (fun i _=>((A i).pow 2).const_mul
    (if i=0 then -1 else (1:ℝ)))
  rw [←dist_vel]
  convert B using 1
  · funext t
    unfold dist2 minkowski4
    apply sum_congr rfl
    intro i _
    simp only [Pi.sub_apply,Pi.pow_apply]
    ring
  · simp only [path_zero, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]

/-- Actual null adjacent intervals stay null to first order. -/
theorem null_first_order(b x y:Vec)(N:dist2 x y=0):
    HasDerivAt (fun t=>dist2 (path b x t) (path b y t)) 0 0:=by
  simpa [N] using dist_jet b x y

theorem log_weight(b x y:Vec)(N:dist2 x y≠0):
    HasDerivAt (fun t=>log (dist2 (path b x t) (path b y t)))
      (2*(minkowski4 b x+minkowski4 b y)) 0:=by
  have H:dist2 (path b x 0) (path b y 0)≠0:=by simpa [path_zero] using N
  convert (dist_jet b x y).log H using 1
  rw [path_zero,path_zero]
  field_simp [N]

/-- Uniform dilation of true nonzero intervals. -/
def dilPath(x:Vec)(t:ℝ):Vec:=fun i=>(1+t)*x i
theorem dil_dist(x y:Vec)(t:ℝ):
    dist2 (dilPath x t) (dilPath y t)=(1+t)^2*dist2 x y:=by
  simp [dist2,minkowski4,dilPath,Fin.sum_univ_four,Pi.sub_apply]
  ring

theorem dil_log(x y:Vec)(N:dist2 x y≠0):
    HasDerivAt (fun t=>log (dist2 (dilPath x t) (dilPath y t))) 2 0:=by
  simp_rw [dil_dist]
  have D:=(((hasDerivAt_id' (0:ℝ)).const_add 1).pow 2).mul_const (dist2 x y)
  have H:=D.log (by simpa using N)
  convert H using 1
  simp only [Pi.pow_apply,zero_add,add_zero,id_eq,one_pow,Nat.reduceSubDiff,pow_one,one_mul]
  field_simp [N] <;> norm_num

#print axioms log_weight
#print axioms null_first_order
#print axioms dil_log
end AdS5CFT4.Perturbative.NullPolygonWard
