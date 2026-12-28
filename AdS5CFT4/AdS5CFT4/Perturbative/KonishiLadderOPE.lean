import AdS5CFT4.Perturbative.KonishiLadderPrefactors
import AdS5CFT4.Perturbative.KonishiLadderOriginalDiagonal

/-! Selected scalar singlet OPE of 2222. The physical Lagrangian-insertion
source is Eden et al. 1108.3557v3 Eq.3.13,3.16. Their graph-to-ladder identity
is an external input, not inferred from the expected OPE coefficients.
Here the actual geometrical cross ratios, all three ladder orientations,
and the quadratic box term have independent convergent-limit proofs. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiLadder
open Real Set Filter BES
open scoped Topology

-- Four collinear Euclidean points 0,b,1,1+b. This is a legitimate OPE path
-- for 0<b<1 and normalized x13²=x24²=1.
def pts(b:ℝ):Fin 4→ℝ:=![0,b,1,1+b]
def dist2(b:ℝ)(i j:Fin 4):ℝ:=(pts b i-pts b j)^2
def uvU(b:ℝ):ℝ:=dist2 b 0 1*dist2 b 2 3/(dist2 b 0 2*dist2 b 1 3)
def uvV(b:ℝ):ℝ:=dist2 b 0 3*dist2 b 1 2/(dist2 b 0 2*dist2 b 1 3)

theorem genuine_cross_ratios(b:ℝ):
    uvU b=(b^2)^2 ∧ uvV b=(1-b^2)^2:=by
  constructor <;> simp [uvU,uvV,dist2,pts,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> ring

-- The actual real coordinate after the Möbius transformation c→0,d→∞,a→1.
def ladderRoot(b:ℝ)(i j k l:Fin 4):ℝ:=
  (pts b j-pts b k)*(pts b i-pts b l)/
  ((pts b j-pts b l)*(pts b i-pts b k))
def ladderDen(b:ℝ)(i j k l:Fin 4):ℝ:=dist2 b i k*dist2 b j l

theorem true_ladder_orientations(b:ℝ)(B:0<b)(C:b<1):
    ladderRoot b 0 1 2 3=1-b^2 ∧ ladderDen b 0 1 2 3=1 ∧
    ladderRoot b 2 0 1 3= -(b^2)/(1-b^2) ∧ ladderDen b 2 0 1 3=(1-b^2)^2 ∧
    ladderRoot b 3 0 1 2=b^2 ∧ ladderDen b 3 0 1 2=1:=by
  have H:1-b≠0:=(sub_pos.mpr C).ne'
  have J:1+b≠0:=by positivity
  have K:1-b^2≠0:=by nlinarith
  constructor
  · simp [ladderRoot,pts];ring
  constructor
  · simp [ladderDen,dist2,pts]
  constructor
  · simp [ladderRoot,pts]
    field_simp [H,J,K,show b-1≠0 by linarith,show -1-b≠0 by linarith] <;> ring <;> field_simp [show -1-b≠0 by linarith] <;> ring
  constructor
  · simp [ladderDen,dist2,pts];ring
  constructor
  · simp [ladderRoot,pts];ring
  · simp [ladderDen,dist2,pts]

-- r=b², u=r², v=(1−r)². Literal source combination of ladders and g².
def F1(r:ℝ):ℝ:= -(phi1 r)/4
def F2(r:ℝ):ℝ:=
  2*(phi2 (1-r)/16+phi2 (crossed r)/(16*(1-r)^2)+phi2 r/16)+
  (r^2+1+(1-r)^2)/2*((phi1 r)/4)^2

theorem physical_one_loop_limit :
    Tendsto (fun r=>F1 r-(log r/2-1/2)) (𝓝[>] 0) (𝓝 0):=by
  have H:=one_small.const_mul (-1/4)
  simp only [mul_zero] at H
  apply H.congr'
  exact Eventually.of_forall (fun r=>by unfold F1;ring)

theorem physical_two_loop_limit :
    Tendsto (fun r=>F2 r-(3/4*(log r)^2-2*log r+3/4*zeta 3+7/4)) (𝓝[>] 0) (𝓝 0):=by
  have A:Tendsto (fun r=>phi2 (1-r)-6*zeta 3) (𝓝[>] 0) (𝓝 0):=by
    simpa using endpoint_l2.sub (tendsto_const_nhds (x:=6*zeta 3))
  have B:Tendsto (fun r=>phi2 r-leading r) (𝓝[>] 0) (𝓝 0):=two_small
  have H:=(((A.add crossed_physical_limit).add B).const_mul (1/8)).add
    (box_square_prefactor.const_mul (1/16))
  simp only [zero_add,mul_zero,add_zero] at H
  apply H.congr'
  filter_upwards [small_right] with r S
  unfold F2 leading boxLeading
  field_simp [show 1-r≠0 from (sub_pos.mpr S).ne'] <;> ring

#print axioms genuine_cross_ratios
#print axioms true_ladder_orientations
#print axioms physical_two_loop_limit
end AdS5CFT4.Perturbative.KonishiLadder
