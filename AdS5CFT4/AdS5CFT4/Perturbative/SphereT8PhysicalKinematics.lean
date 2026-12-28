import AdS5CFT4.Perturbative.SphereT8Transverse
import AdS5CFT4.Perturbative.SphereReggeTrajectory

/-! Actual four incoming 10d null momenta in their COM scattering
plane (time, two spatial axes); two independent transverse spacelike
unit spectator polarizations lie outside that plane. Their tensor
product is a physical NSNS massless state (not claimed separately
pure-graviton for this unsymmetrized product). -/
noncomputable section
namespace AdS5CFT4.Perturbative.ReggeT8
open Real Matrix Finset Filter
open scoped Matrix Topology BigOperators

def coords(t x y:ℝ):V:=![t,x,y,0,0,0,0,0,0,0]
def eLeft:V:=![0,0,0,1,0,0,0,0,0,0]
def eRight:V:=![0,0,0,0,1,0,0,0,0,0]

theorem dot_coords (t x y T X Y:ℝ):dot (coords t x y) (coords T X Y)=t*T-x*X-y*Y:=by
  norm_num [dot,metric,coords,Fin.sum_univ_succ]
  <;>ring
theorem eLeft_norm:dot eLeft eLeft= -1:=by norm_num [dot,metric,eLeft,Fin.sum_univ_succ]
theorem eRight_norm:dot eRight eRight= -1:=by norm_num [dot,metric,eRight,Fin.sum_univ_succ]
theorem eLeftRight:dot eLeft eRight=0:=by norm_num [dot,metric,eLeft,eRight,Fin.sum_univ_succ]
theorem coords_eLeft(t x y:ℝ):dot (coords t x y) eLeft=0:=by
  norm_num [dot,metric,coords,eLeft,Fin.sum_univ_succ]
theorem coords_eRight(t x y:ℝ):dot (coords t x y) eRight=0:=by
  norm_num [dot,metric,coords,eRight,Fin.sum_univ_succ]

def energy (s:ℝ):ℝ:=sqrt s/2
def angleC(b s:ℝ):ℝ:=1-2*b/s
def angleS(b s:ℝ):ℝ:=sqrt (1-angleC b s^2)

def p1(s:ℝ):V:=coords (energy s) (energy s) 0
def p2(s:ℝ):V:=coords (energy s) (-energy s) 0
def p3(b s:ℝ):V:=coords (-energy s) (-energy s*angleC b s) (-energy s*angleS b s)
def p4(b s:ℝ):V:=coords (-energy s) (energy s*angleC b s) (energy s*angleS b s)

theorem energy_sq {s:ℝ}(hs:0<s):energy s^2=s/4:=by
  unfold energy
  rw [div_pow,sq_sqrt hs.le]
  norm_num

theorem angle_norm {b s:ℝ}(hb:0<b)(hs:b<s):
    angleC b s^2+angleS b s^2=1:=by
  have sp:0<s:=hb.trans hs
  have X:0<b/s:=div_pos hb sp
  have Y:b/s<1:=(div_lt_one sp).2 hs
  have H:0≤1-angleC b s^2:=by
    unfold angleC
    rw [mul_div_assoc]
    have L:0≤(b/s)*(1-b/s):=mul_nonneg X.le (sub_nonneg.mpr Y.le)
    nlinarith
  rw [angleS,sq_sqrt H]
  ring

theorem all_null {b s:ℝ}(hb:0<b)(hs:b<s):
    dot (p1 s) (p1 s)=0 ∧ dot (p2 s) (p2 s)=0 ∧
      dot (p3 b s) (p3 b s)=0 ∧ dot (p4 b s) (p4 b s)=0:=by
  have E:=angle_norm hb hs
  have F:=congrArg (fun x:ℝ=>energy s^2*x) E
  unfold p1 p2 p3 p4
  simp only [dot_coords]
  constructor
  · ring
  constructor
  · ring
  constructor <;>nlinarith [F]

theorem momentum_conservation (b s:ℝ):p1 s+p2 s+p3 b s+p4 b s=0:=by
  funext i
  fin_cases i <;>simp [p1,p2,p3,p4,coords] <;>ring

theorem pair_invariants {b s:ℝ}(hb:0<b)(hs:b<s):
    dot (p1 s) (p2 s)=s/2 ∧ dot (p3 b s) (p4 b s)=s/2 ∧
    dot (p1 s) (p3 b s)= -b/2 ∧ dot (p2 s) (p4 b s)= -b/2 ∧
    dot (p1 s) (p4 b s)= -(s-b)/2 ∧ dot (p2 s) (p3 b s)= -(s-b)/2:=by
  have sp:=hb.trans hs
  have E:=energy_sq sp
  have N:=congrArg (fun x:ℝ=>energy s^2*x) (angle_norm hb hs)
  have A:energy s^2*(1-angleC b s)=b/2:=by
    rw [E,angleC];field_simp [sp.ne'] <;> ring
  have B:energy s^2*(1+angleC b s)=(s-b)/2:=by
    rw [E,angleC];field_simp [sp.ne'] <;>ring
  unfold p1 p2 p3 p4
  simp only [dot_coords]
  exact ⟨by nlinarith [E],by nlinarith [E,N],by nlinarith [A],
    by nlinarith [A],by nlinarith [B],by nlinarith [B]⟩

def t8Left (b s:ℝ):ℝ:=t8 (F (p1 s) eLeft) (F (p2 s) eLeft) (F (p3 b s) eLeft) (F (p4 b s) eLeft)
def t8Right (b s:ℝ):ℝ:=t8 (F (p1 s) eRight) (F (p2 s) eRight) (F (p3 b s) eRight) (F (p4 b s) eRight)

theorem t8Left_actual {b s:ℝ}(hb:0<b)(hs:b<s):
    t8Left b s=2*(s^2+b^2+(s-b)^2):=by
  unfold t8Left
  rw [t8_transverse (p1 s) (p2 s) (p3 b s) (p4 b s) eLeft
    (by exact coords_eLeft _ _ _) (by exact coords_eLeft _ _ _) (by exact coords_eLeft _ _ _) (by exact coords_eLeft _ _ _) eLeft_norm]
  rcases pair_invariants hb hs with ⟨A,B,C,D,E,G⟩
  rw [A,B,C,D,E,G]
  ring

theorem t8Right_actual {b s:ℝ}(hb:0<b)(hs:b<s):
    t8Right b s=2*(s^2+b^2+(s-b)^2):=by
  unfold t8Right
  rw [t8_transverse (p1 s) (p2 s) (p3 b s) (p4 b s) eRight
    (by exact coords_eRight _ _ _) (by exact coords_eRight _ _ _) (by exact coords_eRight _ _ _) (by exact coords_eRight _ _ _) eRight_norm]
  rcases pair_invariants hb hs with ⟨A,B,C,D,E,G⟩
  rw [A,B,C,D,E,G]
  ring

/-- The usual closed-string factorized left/right kinematic tensor in our
stated t8 normalization. State eLeft⊗eRight has the actual nonzero
leading degree-four factor (two t8 factors each degree two in s). -/
def NSNSFactor (b s:ℝ):ℝ:=t8Left b s*t8Right b s

theorem NSNSFactor_actual {b s:ℝ}(hb:0<b)(hs:b<s):
    NSNSFactor b s=4*(s^2+b^2+(s-b)^2)^2:=by
  rw [NSNSFactor,t8Left_actual hb hs,t8Right_actual hb hs]
  ring

theorem NSNSFactor_limit {b:ℝ}(hb:0<b):
    Tendsto (fun s:ℝ=>|NSNSFactor b s|/s^4) atTop (𝓝 16):=by
  have L:Tendsto (fun s:ℝ=>b/s) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul b
  have R:=(((tendsto_const_nhds (x:=(1:ℝ))).add (L.pow 2)).add
    (((tendsto_const_nhds (x:=(1:ℝ))).sub L).pow 2)).pow 2 |>.const_mul 4
  apply (show Tendsto (fun s:ℝ=>4*(1+(b/s)^2+(1-b/s)^2)^2) atTop (𝓝 16) from by norm_num at R ⊢;exact R).congr'
  filter_upwards [eventually_gt_atTop b] with s hs
  have hp:=hb.trans hs
  rw [NSNSFactor_actual hb hs,abs_of_nonneg (by positivity)]
  field_simp [hp.ne'] <;>ring

theorem concrete_NSNS_Regge {b r:ℝ}(hb:0<b)(A:sin (π*r)≠0)(B:sin (π*b)≠0)(C:sin (π*(r-b))≠0):
    Tendsto (fun n:ℕ=>log |Regge.reggeTensorAmplitude (NSNSFactor b) b (Regge.ray r n)|/
      log (Regge.ray r n)) atTop (𝓝 (2-2*b)):=
  Regge.true_tensor_spin hb (show 0<(16:ℝ) by norm_num) A B C _ ((NSNSFactor_limit hb).comp (Regge.ray_tendsto r))

theorem concrete_NSNS_ray {b:ℝ}(hb:0<b)(B:sin (π*b)≠0):
    ∃ r:ℝ,0<r ∧ r<1 ∧ Tendsto
      (fun n:ℕ=>log |Regge.reggeTensorAmplitude (NSNSFactor b) b (Regge.ray r n)|/
        log (Regge.ray r n)) atTop (𝓝 (2-2*b)):=by
  obtain ⟨r,hr,hr1,A,C⟩:=Regge.phase_exists b
  exact ⟨r,hr,hr1,concrete_NSNS_Regge hb A B C⟩

#print axioms all_null
#print axioms momentum_conservation
#print axioms pair_invariants
#print axioms NSNSFactor_actual
#print axioms NSNSFactor_limit
#print axioms concrete_NSNS_Regge
end AdS5CFT4.Perturbative.ReggeT8
