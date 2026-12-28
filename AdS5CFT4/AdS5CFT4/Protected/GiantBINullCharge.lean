import AdS5CFT4.Protected.GiantBINullHopf

/-! Actual round Hopf angular momentum source of the circular
null solution. A time-dependent displacement along the third
unit round Killing generator changes the physical induced
metric, not the coordinate F. The conventional sign here uses
the frame velocity −s K, so differentiating the action in s
gives positive momentum along the selected axis. The original
determinant gives this Noether source and matches its excitation
energy exactly. No quantum or supersymmetry claim is implicit. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantBI.Null
open GiantFluct AdS4CFT3.OneLoop.Frame
open AdS5CFT4.Moduli.D3BornInfeld
open Matrix Real Quaternion
open scoped Quaternion RealInnerProductSpace

def rotation(t:ℝ):H:=⟨cos t,0,0,sin t⟩
def rotationFlow(t:ℝ)(q:H):H:=q*rotation t

lemma rotation_norm(t:ℝ):‖rotation t‖=1:=by
 have H:Quaternion.normSq (rotation t)=1:=by
  rw [Quaternion.normSq_def']
  simp [rotation]
 rw [Quaternion.normSq_eq_norm_mul_self] at H
 nlinarith [norm_nonneg (rotation t)]

theorem actual_Killing_flow(t:ℝ):Isometry (rotationFlow t):=by
 intro x y
 rw [edist_dist,edist_dist]
 congr 1
 rw [dist_eq_norm,dist_eq_norm,rotationFlow,rotationFlow,←sub_mul,norm_mul,rotation_norm,mul_one]

lemma rotationFlow_read(t:ℝ)(q:H):rotationFlow t q=cos t • q+sin t • frame 2 q:=by
 ext <;>simp [rotationFlow,rotation,frame,AdS4CFT3.OneLoop.Frame.axis,
  Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;>ring

theorem original_Killing_generator(q:H):
 HasDerivAt (fun t:ℝ=>rotationFlow t q) (frame 2 q) 0:=by
 have H:=((hasDerivAt_cos 0).smul_const q).add ((hasDerivAt_sin 0).smul_const (frame 2 q))
 simp_rw [rotationFlow_read]
 convert H using 1
 simp

def shiftedFrame(q:H)(s:ℝ):Fin 4→H:=
 ![(-s) • frame 2 q,frame 0 q,frame 1 q,frame 2 q]
def shiftedGram(q:H)(s:ℝ)(i j:Fin 4):ℝ:=
 -ti i*ti j+inner ℝ (shiftedFrame q s i) (shiftedFrame q s j)

/-- Literal physical matrix for an arbitrary electric/magnetic pair
in the first two body axes and the angular time-source shift. -/
def shiftedMatrix(e₀ e₁ b₀ b₁ s:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
 !![-1+s^2,e₀,e₁,-s;
    -e₀,1,0,-b₁;
    -e₁,0,1,b₀;
    -s,b₁,-b₀,1]

theorem actual_shifted_metric(q:H)(hq:‖q‖=1)(e₀ e₁ b₀ b₁ s:ℝ):
 (fun i j=>shiftedGram q s i j+fieldStrength ![e₀,e₁,0] ![b₀,b₁,0] i j:Matrix (Fin 4) (Fin 4) ℝ)=
 shiftedMatrix e₀ e₁ b₀ b₁ s:=by
 have U(i:Fin 3):‖frame i q‖=1:=by
  have G:=frame_orthonormal hq i i
  rw [real_inner_self_eq_norm_sq] at G
  simp at G
  rcases G with G|G
  · exact G
  · linarith [norm_nonneg (frame i q)]
 ext i j
 fin_cases i <;>fin_cases j <;>simp [U,norm_smul,Real.norm_eq_abs,shiftedGram,shiftedFrame,shiftedMatrix,fieldStrength,ti,frame_orthonormal hq,
    real_inner_smul_left,real_inner_smul_right] <;>ring

theorem shifted_DBI_det(e₀ e₁ b₀ b₁ s:ℝ):
 -(shiftedMatrix e₀ e₁ b₀ b₁ s).det=
 radicand ![e₀+s*b₁,e₁-s*b₀,0] ![b₀,b₁,0]:=by
 unfold shiftedMatrix radicand D Moduli.D3BornInfeld.sq Moduli.D3BornInfeld.dot
 rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
 simp [Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ]
 ring

def circularL(c t s:ℝ):ℝ:=
 1-sqrt (-(shiftedMatrix (EE c t 0) (EE c t 1) (BB c t 0) (BB c t 1) s).det)

theorem actual_Noether_source(c t:ℝ):
 HasDerivAt (circularL c t) (4*c^2) 0:=by
 have D:=physical_electric_derivative
   (e:=EE c t) (b:=BB c t)
   (show 0<radicand (EE c t) (BB c t) by rw [rad_read];norm_num)
   ![BB c t 1,-BB c t 0,0]
 have H:(circularL c t)=(fun s=>lagrangian (path (EE c t) ![BB c t 1,-BB c t 0,0] s) (BB c t)):=by
  funext s
  unfold circularL lagrangian
  rw [shifted_DBI_det]
  have X:(![EE c t 0+s*BB c t 1,EE c t 1-s*BB c t 0,0]:Vec)=path (EE c t) ![BB c t 1,-BB c t 0,0] s:=by
   funext i
   fin_cases i <;>simp [EE,path] <;>ring
  have Y:(![BB c t 0,BB c t 1,0]:Vec)=BB c t:=by
   funext i
   fin_cases i <;>simp [BB,A,scale]
  rw [X,Y]
 rw [H]
 apply D.congr_deriv
 rw [(all_responses c t).1]
 have P:=congrFun (poynting c t) (2:Fin 3)
 rw [(all_responses c t).1] at P
 simpa [cross,Moduli.D3BornInfeld.dot,sub_eq_add_neg,mul_comm] using P

def angularCharge(N:ℕ)(c t:ℝ):ℝ:=(N:ℝ)*deriv (circularL c t) 0
def actualExcitation(N:ℕ)(c t:ℝ):ℝ:=(N:ℝ)*ham (displacement (EE c t) (BB c t)) (BB c t)

theorem physical_charge_energy(N:ℕ)(c t:ℝ):
 angularCharge N c t=actualExcitation N c t ∧ actualExcitation N c t=4*(N:ℝ)*c^2:=by
 unfold angularCharge actualExcitation
 rw [(actual_Noether_source c t).deriv,energy_read]
 constructor <;>ring

#print axioms actual_Killing_flow
#print axioms original_Killing_generator
#print axioms actual_Noether_source
#print axioms physical_charge_energy
end AdS5CFT4.Protected.GiantBI.Null
