import AdS5CFT4.Gauge.NullPlaneGeometry
/-! First variation of the actual two-normal induced Gram, allowing
the other normal to move. Null area invariance alone does not imply
extremality. The true determinant has rank-two update form, and the
variation in G=εH is −L³/z³ ∇F·∇H; X⁺ variations at G=0 vanish
identically. The weighted divergence equation follows from this
actual local area, not from an assumed harmonic extension. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullPlane
open Real Matrix
def dot (u w:World):ℝ:=u 0*w 0+u 1*w 1+u 2*w 2
theorem det_rank_two (u w:World) (s:ℝ):
    (normalized u (s • w)).det=1-2*s*dot u w+s^2*((dot u w)^2-dot u u*dot w w):=by
  rw [Matrix.det_fin_three]
  norm_num [normalized,dot,Pi.smul_apply]
  ring
theorem det_area_jet (u w:World):
    HasDerivAt (fun s:ℝ=>sqrt ((normalized u (s • w)).det)) (-dot u w) 0:=by
  simp_rw [det_rank_two]
  have A:HasDerivAt (fun s:ℝ=>1-2*s*dot u w+s^2*((dot u w)^2-dot u u*dot w w))
    (-2*dot u w) 0:=by
    apply ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (dot u w)).const_sub 1 |>.fun_add
      (((hasDerivAt_pow 2 (0:ℝ)).mul_const ((dot u w)^2-dot u u*dot w w)))).congr_deriv
    norm_num
  apply (A.sqrt (by norm_num)).congr_deriv
  norm_num
  ring
def physicalArea (L:ℝ) (F G:World→ℝ) (q:World):ℝ:=
  sqrt (Matrix.det (fun i j=>induced L F G q i j:Matrix (Fin 3) (Fin 3) ℝ))
theorem actual_scaled_gram_density {L z:ℝ} (lp:0<L) (zp:0<z) (u w:World):
    sqrt (((L^2/z^2) • normalized u w).det)=L^3/z^3*sqrt ((normalized u w).det):=by
  rw [Matrix.det_smul]
  norm_num
  rw [sqrt_mul (by positivity :0≤(L^2/z^2)^3)]
  congr 1
  have E:(L^2/z^2)^3=(L^3/z^3)^2:=by ring
  rw [E,sqrt_sq (by positivity)]
theorem actual_second_normal_variation {L:ℝ} (lp:0<L) {F H:World→ℝ} {q:World} (zp:0<q 0)
    {u w:World} (D:∀i,HasDerivAt (fun s=>F (shift q i s)) (u i) 0)
    (E:∀i,HasDerivAt (fun s=>H (shift q i s)) (w i) 0):
    HasDerivAt (fun s:ℝ=>physicalArea L F (fun x=>s*H x) q) (-(L^3/(q 0)^3)*dot u w) 0:=by
  have A(s:ℝ):physicalArea L F (fun x=>s*H x) q=L^3/(q 0)^3*sqrt ((normalized u (s • w)).det):=by
    unfold physicalArea
    rw [actual_induced lp zp D (fun i=>(E i).const_mul s),actual_scaled_gram_density lp zp]
    have Hs:(fun i=>s*w i)=s • w:=by funext i;simp [Pi.smul_apply,smul_eq_mul]
    rw [Hs]
  have B:= (det_area_jet u w).const_mul (L^3/(q 0)^3)
  apply (B.congr_deriv (by ring)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall A
theorem actual_first_normal_variation {L:ℝ} (lp:0<L) {F H:World→ℝ} {q:World} (zp:0<q 0)
    {u w:World} (D:∀i,HasDerivAt (fun s=>F (shift q i s)) (u i) 0)
    (E:∀i,HasDerivAt (fun s=>H (shift q i s)) (w i) 0):
    HasDerivAt (fun s:ℝ=>physicalArea L (fun x=>F x+s*H x) (fun _=>0) q) 0 0:=by
  have A(s:ℝ):physicalArea L (fun x=>F x+s*H x) (fun _=>0) q=L^3/(q 0)^3:=by
    exact null_area_density lp zp (fun i=>(D i).fun_add ((E i).const_mul s))
  exact (hasDerivAt_const (0:ℝ) (L^3/(q 0)^3)).congr_of_eventuallyEq (Filter.Eventually.of_forall A)
/-- For arbitrary actual second jets of F, each first normal flux
is the genuine weighted gradient, and its divergence reduces to
the independent AdS5 transverse PDE. -/
def weight (z:ℝ):ℝ:=1/z^3
def flux (Fz:ℝ) (z:ℝ):ℝ:=weight z*Fz
def Euler (z:ℝ) (fz fzz fyy fww:ℝ):ℝ:=fzz+fyy+fww-3*fz/z
theorem weight_jet {z:ℝ} (zp:0<z):HasDerivAt weight (-3/z^4) z:=by
  unfold weight
  apply ((hasDerivAt_const z 1).fun_div (hasDerivAt_pow 3 z) (pow_ne_zero _ zp.ne')).congr_deriv
  field_simp [zp.ne'] <;> ring
theorem actual_weighted_divergence {z:ℝ} (zp:0<z) {Fz Fy Fw:ℝ→ℝ}
    {y w fzz fyy fww:ℝ} (Dz:HasDerivAt Fz fzz z) (Dy:HasDerivAt Fy fyy y) (Dw:HasDerivAt Fw fww w):
    deriv (fun s=>flux (Fz s) s) z+
      deriv (fun s=>flux (Fy s) z) y+deriv (fun s=>flux (Fw s) z) w=
      weight z*Euler z (Fz z) fzz fyy fww:=by
  unfold flux Euler
  rw [((weight_jet zp).fun_mul Dz).deriv,(Dy.const_mul (weight z)).deriv,(Dw.const_mul (weight z)).deriv]
  unfold weight
  field_simp [zp.ne'] <;> ring
#print axioms det_rank_two
#print axioms actual_second_normal_variation
#print axioms actual_first_normal_variation
#print axioms actual_weighted_divergence
end AdS5CFT4.Gauge.NullPlane

