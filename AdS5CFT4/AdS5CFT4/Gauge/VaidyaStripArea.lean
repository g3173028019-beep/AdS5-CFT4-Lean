import AdS5CFT4.Gauge.VaidyaNullDust
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Actual planar 3-dimensional codimension-two HRT strip in 5d Vaidya.
The world-volume embedding uses advanced time as a monotone parameter,
one physical strip direction X(v), and two Cartesian transverse axes.
The induced metric is computed from coordinate derivatives of that
embedding in the actual time-dependent bulk metric. Not the circular
AdS4 disk or a static surface. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya.Strip
open Real Matrix AdS5CFT4.Moduli.Black Ix
open AdS5CFT4.Gauge.Vaidya
abbrev World:=Fin 3→ℝ
def shift (P:World) (i:Fin 3) (e:ℝ):World:=fun j=>P j+if j=i then e else 0
def embed (X R:ℝ→ℝ) (P:World):Ix→ℝ
  | v=>P 0
  | Ix.r=>R (P 0)
  | x i=>if i=0 then X (P 0) else P i
def tangent (X R:ℝ→ℝ) (P:World) (j:Fin 3) (a:Ix):ℝ:=
  deriv (fun e=>embed X R (shift P j e) a) 0
def tangentTable (u w:ℝ) (j:Fin 3) (a:Ix):ℝ:=
  match a with
  | v=>if j=0 then 1 else 0
  | Ix.r=>if j=0 then w else 0
  | x i=>if i=0 then (if j=0 then u else 0) else if i=j then 1 else 0
theorem actual_tangent {X R:ℝ→ℝ} {P:World} {u w:ℝ} (DX:HasDerivAt X u (P 0))
    (DR:HasDerivAt R w (P 0)) (j:Fin 3) (a:Ix):
    tangent X R P j a=tangentTable u w j a:=by
  have A:=DX.comp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add (P 0)) (by simp)
  have B:=DR.comp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add (P 0)) (by simp)
  have hX:deriv (fun e:ℝ=>X (P 0+e)) 0=u:=by simpa [Function.comp_def] using A.deriv
  have hR:deriv (fun e:ℝ=>R (P 0+e)) 0=w:=by simpa [Function.comp_def] using B.deriv
  have hlin (i:Fin 3):deriv (fun e:ℝ=>P i+e) 0=1:=((hasDerivAt_id' (0:ℝ)).const_add (P i)).deriv
  cases a with
  | v=>fin_cases j <;>norm_num [tangent,embed,shift,tangentTable,Function.comp_def,deriv_const,hlin,hX,hR]
  | r=>fin_cases j <;>norm_num [tangent,embed,shift,tangentTable,Function.comp_def,deriv_const,hlin,hX,hR]
  | x i=>fin_cases i <;>fin_cases j <;>norm_num [tangent,embed,shift,tangentTable,Function.comp_def,deriv_const,hlin,hX,hR]
def A (L r:ℝ):ℝ:=r^2/L^2
def q (L m r u w:ℝ):ℝ:=A L r*u^2-f L m r+2*w
def induced (L:ℝ) (m X R:ℝ→ℝ) (P:World) (i j:Fin 3):ℝ:=
  pair (dynamicMetric L m (P 0) (R (P 0))) (tangent X R P i) (tangent X R P j)
def inducedTable (L m r u w:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>if i=j then
  if i=0 then q L m r u w else A L r else 0
theorem actual_induced {L:ℝ} {m X R:ℝ→ℝ} {P:World} {u w:ℝ} (DX:HasDerivAt X u (P 0))
    (DR:HasDerivAt R w (P 0)) (i j:Fin 3):
    induced L m X R P i j=inducedTable L (m (P 0)) (R (P 0)) u w i j:=by
  unfold induced
  have T:tangent X R P=tangentTable u w:=by funext j a;exact actual_tangent DX DR j a
  rw [T]
  fin_cases i <;>fin_cases j <;>
    norm_num [pair,sum5,dynamicMetric,metric,tangentTable,inducedTable,q,A,Fin.sum_univ_three]
  all_goals ring
def areaDensity (L:ℝ) (m X R:ℝ→ℝ) (P:World):ℝ:=
  sqrt (Matrix.det (fun i j=>induced L m X R P i j : Matrix (Fin 3) (Fin 3) ℝ))
def lag (L m r u w:ℝ):ℝ:=A L r*sqrt (q L m r u w)
theorem actual_area_density {L:ℝ} {m X R:ℝ→ℝ} {P:World} {u w:ℝ} (DX:HasDerivAt X u (P 0))
    (DR:HasDerivAt R w (P 0)) (hr:0<R (P 0)) (hl:0<L)
    (Q:0<q L (m (P 0)) (R (P 0)) u w):
    areaDensity L m X R P=lag L (m (P 0)) (R (P 0)) u w:=by
  unfold areaDensity lag
  rw [show (fun i j=>induced L m X R P i j : Matrix (Fin 3) (Fin 3) ℝ)=
      inducedTable L (m (P 0)) (R (P 0)) u w by funext i j;exact actual_induced DX DR i j]
  rw [Matrix.det_fin_three]
  norm_num [inducedTable]
  have P0:0≤A L (R (P 0)):=by unfold A;positivity
  rw [show q L (m (P 0)) (R (P 0)) u w*A L (R (P 0))*A L (R (P 0))=
      (A L (R (P 0)))^2*q L (m (P 0)) (R (P 0)) u w by ring]
  rw [sqrt_mul (sq_nonneg _),sqrt_sq P0]
#print axioms actual_tangent
#print axioms actual_induced
#print axioms actual_area_density
end AdS5CFT4.Gauge.Vaidya.Strip
