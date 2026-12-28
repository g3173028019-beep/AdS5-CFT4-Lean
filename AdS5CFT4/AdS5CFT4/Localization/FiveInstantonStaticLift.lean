import AdS5CFT4.Localization.FiveInstantonSpatialEOM
import AdS5CFT4.Localization.FiveInstantonLorentz
/-! # Actual static extension of the BPST connection solves 5d YM
A₀=0, A_{i+1}(t,x)=A_i(x); the genuine five-dimensional coordinate
derivative gives every original temporal curvature zero and the
spatial components unchanged. The Lorentzian covariant Euler
equations including the temporal Gauss constraint follow exactly.
-/
open Finset Real
noncomputable section
namespace AdS5CFT4.Localization.FiveInstanton
open BPSTConnection
open AdS4CFT3.OneLoop.Frame (eps)
abbrev X5:=Fin 5→ℝ
def spatial(x:X5):X:=fun i↦x i.succ
def shift5(x:X5)(k:Fin 5)(s:ℝ):X5:=fun i↦x i+if i=k then s else 0
def diff5(k:Fin 5)(f:X5→ℝ)(x:X5):ℝ:=deriv (fun s↦f (shift5 x k s)) 0
theorem static_shift(x:X5)(s:ℝ):spatial (shift5 x 0 s)=spatial x:=by
  funext i;simp [spatial,shift5]
theorem spatial_shift(x:X5)(k:Fin 4)(s:ℝ):spatial (shift5 x k.succ s)=shift (spatial x) k s:=by
  funext i;simp [spatial,shift5,shift]
theorem diff5_time(f:X→ℝ)(x:X5):diff5 0 (fun y↦f (spatial y)) x=0:=by
  unfold diff5;simp_rw [static_shift]
  exact deriv_const _ _
theorem diff5_spatial(f:X→ℝ)(x:X5)(i:Fin 4):
    diff5 i.succ (fun y↦f (spatial y)) x=coordD i f (spatial x):=by
  unfold diff5 coordD;simp_rw [spatial_shift]
def liftA(r:ℝ)(x:X5)(a:Fin 3)(i:Fin 5):ℝ:=
  Fin.cases 0 (fun j↦A r (spatial x) a j) i
def liftF(r:ℝ)(x:X5)(a:Fin 3)(i j:Fin 5):ℝ:=
  diff5 i (fun y↦liftA r y a j) x-diff5 j (fun y↦liftA r y a i) x+
  ∑b:Fin 3,∑c:Fin 3,eps a b c*liftA r x b i*liftA r x c j
theorem a_time(r:ℝ)(x:X5)(a:Fin 3):liftA r x a 0=0:=rfl
theorem a_spatial(r:ℝ)(x:X5)(a:Fin 3)(i:Fin 4):liftA r x a i.succ=A r (spatial x) a i:=rfl
theorem f_time(r:ℝ)(x:X5)(a:Fin 3)(j:Fin 5):liftF r x a 0 j=0:=by
  refine Fin.cases ?_ (fun k↦?_) j
  · simp [liftF,a_time,diff5]
  · simp [liftF,a_spatial,a_time,diff5,static_shift]
theorem f_time_other(r:ℝ)(x:X5)(a:Fin 3)(i:Fin 5):liftF r x a i 0=0:=by
  refine Fin.cases ?_ (fun k↦?_) i
  · exact f_time r x a 0
  · simp [liftF,a_spatial,a_time,diff5,static_shift]
theorem f_spatial(r:ℝ)(x:X5)(a:Fin 3)(i j:Fin 4):
    liftF r x a i.succ j.succ=F r (spatial x) a i j:=by
  unfold liftF F diff5 coordD
  simp only [a_spatial,spatial_shift]
def liftYM(r:ℝ)(x:X5)(a:Fin 3)(j:Fin 5):ℝ:=
    ∑i:Fin 5,lorSign i*(diff5 i (fun y↦liftF r y a i j) x+
      ∑b:Fin 3,∑c:Fin 3,eps a b c*liftA r x b i*liftF r x c i j)
theorem actual_gauss(r:ℝ)(x:X5)(a:Fin 3):liftYM r x a 0=0:=by
  simp [liftYM,f_time_other,diff5]
theorem actual_lorentz_eom{r:ℝ}(hr:0<r)(x:X5)(a:Fin 3)(j:Fin 4):
    liftYM r x a j.succ=0:=by
  have H:=actual_spatial_eom hr (spatial x) a j
  unfold spatialEOM coordD at H
  rw [liftYM,Fin.sum_univ_succ]
  simp only [f_time,a_time,lorSign,f_spatial,a_spatial,diff5,spatial_shift]
  simp
  exact H
#print axioms f_time
#print axioms f_spatial
#print axioms actual_gauss
#print axioms actual_lorentz_eom
end AdS5CFT4.Localization.FiveInstanton
