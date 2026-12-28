import AdS5CFT4.Gauge.VaidyaBallDeformation
/-! Genuine AdS5 vacuum null-plane cut. World-volume coordinates
(z,y1,y2), two independent normal graphs F=X⁺, G=X⁻. Physical
coordinates x0=(F−G)/√2 and T=(F+G)/√2, EF v=T−z, r=L²/z.
Original induced metric is L²/z²[I−∇F⊗∇G−∇G⊗∇F], not a
chosen flat cut functional. G=0 gives the exact area of a flat
plane for arbitrary F (extremality in the second normal still
needs the separate weighted Laplace equation). -/
noncomputable section
namespace AdS5CFT4.Gauge.NullPlane
open Real Matrix AdS5CFT4.Moduli.Black Ix
open AdS5CFT4.Gauge.Vaidya
abbrev World:=Fin 3→ℝ
def shift (q:World) (i:Fin 3) (s:ℝ):World:=fun j=>q j+if i=j then s else 0
def embed (L:ℝ) (F G:World→ℝ) (q:World):Ix→ℝ
  | v=>(F q+G q)/sqrt 2-q 0
  | Ix.r=>L^2/q 0
  | x i=>if i=0 then (F q-G q)/sqrt 2 else q i
def tangent (L:ℝ) (F G:World→ℝ) (q:World) (i:Fin 3) (a:Ix):ℝ:=
  deriv (fun s=>embed L F G (shift q i s) a) 0
def jets (L z u w:ℝ) (i:Fin 3) (a:Ix):ℝ:=match a with
  | v=>(u+w)/sqrt 2-(if i=0 then 1 else 0)
  | Ix.r=>if i=0 then -L^2/z^2 else 0
  | x j=>if j=0 then (u-w)/sqrt 2 else if i=j then 1 else 0
theorem shift_jet (q:World) (i j:Fin 3):HasDerivAt (fun s=>shift q i s j) (if i=j then 1 else 0) 0:=by
  by_cases h:i=j
  · simpa [shift,h] using ((hasDerivAt_id' (0:ℝ)).const_add (q j))
  · simpa [shift,h] using hasDerivAt_const (0:ℝ) (q j)
theorem actual_tangent {L:ℝ} {F G:World→ℝ} {q:World} (h:0<q 0)
    (u w:World) (D:∀i,HasDerivAt (fun s=>F (shift q i s)) (u i) 0)
    (E:∀i,HasDerivAt (fun s=>G (shift q i s)) (w i) 0) (i:Fin 3) (a:Ix):
    tangent L F G q i a=jets L (q 0) (u i) (w i) i a:=by
  have H:shift q i 0 0=q 0:=by simp [shift]
  cases a with
  | v=>
    exact (((D i).fun_add (E i)).div_const (sqrt 2) |>.fun_sub (shift_jet q i 0)).deriv
  | r=>
    have J:=((hasDerivAt_const (0:ℝ) (L^2)).fun_div (shift_jet q i 0) (H.symm ▸ h.ne')).deriv
    unfold tangent embed jets at *
    rw [J]
    rw [H]
    split_ifs <;>ring
  | x j=>
    by_cases hj:j=0
    · subst j
      simpa [tangent,embed,jets] using (((D i).fun_sub (E i)).div_const (sqrt 2)).deriv
    · simpa [tangent,embed,jets,hj] using (shift_jet q i j).deriv
def induced (L:ℝ) (F G:World→ℝ) (q:World) (i j:Fin 3):ℝ:=
  Vaidya.pair (dynamicMetric L (fun _=>0) ((F q+G q)/sqrt 2-q 0) (L^2/q 0))
    (tangent L F G q i) (tangent L F G q j)
def normalized (u w:World):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>
  (if i=j then 1 else 0)-u i*w j-w i*u j
theorem original_null_contraction {L z:ℝ} (lp:0<L) (zp:0<z) (u w:World) (i j:Fin 3) (v0:ℝ):
    Vaidya.pair (dynamicMetric L (fun _=>0) v0 (L^2/z))
      (jets L z (u i) (w i) i) (jets L z (u j) (w j) j)=
      L^2/z^2*normalized u w i j:=by
  have h:sqrt (2:ℝ)≠0:=by positivity
  have h2:(sqrt (2:ℝ))^2=2:=sq_sqrt (by norm_num)
  fin_cases i <;>fin_cases j <;>
    norm_num [Vaidya.pair,AdS5CFT4.Moduli.Black.sum5,dynamicMetric,metric,jets,normalized,f,Fin.sum_univ_three]
  all_goals field_simp [lp.ne',zp.ne',h]
  all_goals ring_nf
  all_goals rw [h2]
  all_goals ring
theorem actual_induced {L:ℝ} (lp:0<L) {F G:World→ℝ} {q:World} (h:0<q 0)
    {u w:World} (D:∀i,HasDerivAt (fun s=>F (shift q i s)) (u i) 0)
    (E:∀i,HasDerivAt (fun s=>G (shift q i s)) (w i) 0):
    (fun i j=>induced L F G q i j:Matrix (Fin 3) (Fin 3) ℝ)=(L^2/(q 0)^2) • normalized u w:=by
  have H:tangent L F G q=fun i=>jets L (q 0) (u i) (w i) i:=by
    funext i a;exact actual_tangent h u w D E i a
  funext i j
  unfold induced
  rw [H]
  exact original_null_contraction lp h u w i j _
theorem null_metric (u:World):normalized u 0=1:=by
  ext i j
  by_cases h:i=j <;>simp [normalized,h,Matrix.one_apply]
theorem null_area_density {L:ℝ} (lp:0<L) {F:World→ℝ} {q:World} (h:0<q 0)
    {u:World} (D:∀i,HasDerivAt (fun s=>F (shift q i s)) (u i) 0):
    sqrt (Matrix.det (fun i j=>induced L F (fun _=>0) q i j:Matrix (Fin 3) (Fin 3) ℝ))=L^3/(q 0)^3:=by
  have E:∀i,HasDerivAt (fun s=>0:ℝ→ℝ) ((0:World) i) 0:=by intro i;exact hasDerivAt_const _ _
  rw [actual_induced lp h D E,null_metric,Matrix.det_smul,Matrix.det_one,mul_one]
  norm_num
  have A:(L^2/(q 0)^2)^3=(L^3/(q 0)^3)^2:=by ring
  rw [A,sqrt_sq (by positivity)]
#print axioms actual_tangent
#print axioms actual_induced
#print axioms null_area_density
end AdS5CFT4.Gauge.NullPlane

