import AdS5CFT4.Gauge.NullWaveArea
/-! A genuine static spatial strip or wedge crosscut in pure
AdS5. Reuse the checked 5d FG null-coordinate metric at μ=0.
The original pullback of arbitrary actual radial and horizontal
curves (X(s),Z(s)) and two transverse directions gives the true
length-weighted area density L³/Z³√(X′²+Z′²). No physical AdS4
strip powers have been imported. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real Matrix
open AdS5CFT4.Gauge.NullWave (I metric eta delta)
abbrev W:=AdS5CFT4.Gauge.NullPlane.World
open AdS5CFT4.Gauge.NullPlane (shift_jet)
def embed (X Z:ℝ→ℝ)(q:W):I→ℝ:=
  ![Z (q 0),X (q 0)/sqrt 2,-X (q 0)/sqrt 2,q 1,q 2]
def tangent (X Z:ℝ→ℝ)(q:W)(i:Fin 3)(a:I):ℝ:=
  deriv (fun s=>embed X Z (AdS5CFT4.Gauge.NullPlane.shift q i s) a) 0
def vals (p w:ℝ)(i:Fin 3):I→ℝ:=
  ![if i=0 then w else 0,if i=0 then p/sqrt 2 else 0,
    if i=0 then -p/sqrt 2 else 0,if i=1 then 1 else 0,if i=2 then 1 else 0]
theorem actual_tangent {X Z:ℝ→ℝ}{q:W}{p w:ℝ}(DX:HasDerivAt X p (q 0))
    (DZ:HasDerivAt Z w (q 0))(i:Fin 3)(a:I):
    tangent X Z q i a=vals p w i a:=by
  have A:HasDerivAt (fun s=>X (AdS5CFT4.Gauge.NullPlane.shift q i s 0)) (p*(if i=0 then 1 else 0)) 0:=by
    exact DX.comp_of_eq 0 (shift_jet q i 0) (by simp [AdS5CFT4.Gauge.NullPlane.shift])
  have B:HasDerivAt (fun s=>Z (AdS5CFT4.Gauge.NullPlane.shift q i s 0)) (w*(if i=0 then 1 else 0)) 0:=by
    exact DZ.comp_of_eq 0 (shift_jet q i 0) (by simp [AdS5CFT4.Gauge.NullPlane.shift])
  fin_cases a
  · unfold tangent embed vals
    simp
    rw [B.deriv]
    split_ifs <;>ring
  · unfold tangent embed vals
    simp
    rw [A.deriv]
    split_ifs <;>ring
  · unfold tangent embed vals
    simp
    have C:HasDerivAt (fun s=>-X (AdS5CFT4.Gauge.NullPlane.shift q i s 0)/sqrt 2) (-(p*(if i=0 then 1 else 0))/sqrt 2) 0:=
      A.neg.div_const _
    rw [A.deriv]
    split_ifs <;>ring
  · exact (shift_jet q i 1).deriv
  · exact (shift_jet q i 2).deriv
def gram (L:ℝ)(X Z:ℝ→ℝ)(q:W):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>
  ∑a:I,∑b:I,metric L 0 (Z (q 0)) a b*tangent X Z q i a*tangent X Z q j b
theorem true_gram {L:ℝ}{X Z:ℝ→ℝ}{q:W}{p w:ℝ}(zp:0<Z (q 0))(DX:HasDerivAt X p (q 0))
    (DZ:HasDerivAt Z w (q 0)):
    gram L X Z q=Matrix.diagonal ![L^2/(Z (q 0))^2*(p^2+w^2),L^2/(Z (q 0))^2,L^2/(Z (q 0))^2]:=by
  ext i j
  unfold gram
  simp_rw [actual_tangent DX DZ]
  have h:sqrt (2:ℝ)≠0:=by positivity
  have h2:sqrt (2:ℝ)^2=2:=sq_sqrt (by norm_num)
  fin_cases i <;>fin_cases j <;>
    norm_num [Fin.sum_univ_succ,metric,eta,delta,vals,Matrix.diagonal_apply]
  all_goals try field_simp [h,zp.ne']
  all_goals try ring_nf
  all_goals try rw [h2]
  all_goals ring
def density (L:ℝ)(X Z:ℝ→ℝ)(q:W):ℝ:=sqrt ((gram L X Z q).det)
def curveDensity (L z p w:ℝ):ℝ:=L^3/z^3*sqrt (p^2+w^2)
theorem true_density {L:ℝ}{X Z:ℝ→ℝ}{q:W}{p w:ℝ}(lp:0<L)(zp:0<Z (q 0))
    (DX:HasDerivAt X p (q 0))(DZ:HasDerivAt Z w (q 0)):
    density L X Z q=curveDensity L (Z (q 0)) p w:=by
  rw [density,true_gram zp DX DZ,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]
  have A:L^2/(Z (q 0))^2*(p^2+w^2)*(L^2/(Z (q 0))^2*(L^2/(Z (q 0))^2))=
      (L^3/(Z (q 0))^3)^2*(p^2+w^2):=by ring
  rw [A,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  rfl
def graphDensity(L z p:ℝ):ℝ:=curveDensity L z p 1
theorem graph_momentum {L z:ℝ}(p:ℝ):
    HasDerivAt (graphDensity L z) (L^3/z^3*p/sqrt (1+p^2)) p:=by
  unfold graphDensity curveDensity
  have A:=(((hasDerivAt_pow 2 p).add_const ((1:ℝ)^2)).sqrt (by positivity)).const_mul (L^3/z^3)
  apply A.congr_deriv
  rw [show p^2+(1:ℝ)^2=1+p^2 by ring]
  ring
#print axioms true_density
#print axioms graph_momentum
end AdS5CFT4.Gauge.StripVacuum
