import AdS5CFT4.Perturbative.CuspDictionary

/-! # The homogeneous long string is a local limit of the actual folded GKP solution

Read out all four ambient coordinates from the original AdS quadric. Hold fixed
global time t and signed geodesic radius v in the central unfolded arc, and let
the turning-point radius q grow. Beyond |sinh v| the representative angle and
worldsheet time exist in the actual periodic solution. Its induced metric at
fixed radius is obtained from the same two angular velocities. The convergence
is local in v, not uniform at the receding fold or over the regulated cusp. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP
open Real Penrose AdS5CFT4.Moduli Filter
open scoped Topology
set_option linter.unusedSimpArgs false

def read4 (x : Amb) : Four := ![(x.P+x.Q)/2,x.X 0,(x.P-x.Q)/2,x.X 1]
def centerAngle (q v : ℝ) := arcsin (sinh v/q)
def atRadius (q v t : ℝ) := X q (kappa q) (omega q) (t/kappa q) (centerAngle q v)
def rot4 (u t a b : ℝ) : Four := ![a*cos t,a*sin t,b*cos u,b*sin u]
def homogeneous (v t : ℝ) :=rot4 t t (cosh v) (sinh v)

theorem read_frame (k w t a b : ℝ) :
    read4 (frame k w t a 0 b 0)=rot4 (w*t) (k*t) a b :=by
  funext i;fin_cases i <;>simp [read4,frame,sixAmb,rot4,turnA,turnB] <;>ring

theorem actual_radius {q v : ℝ} (Q : 0<q) (B : |sinh v|≤q) :
    r q (centerAngle q v)=sinh v ∧ c q (centerAngle q v)=cosh v :=by
  have bounds:=abs_le.mp B
  have s := Real.sin_arcsin ((le_div_iff₀ Q).2 (by linarith : -1*q≤sinh v)) ((div_le_iff₀ Q).2 (by linarith : sinh v≤1*q))
  have R : r q (centerAngle q v)=sinh v:=by unfold r centerAngle;rw [s];field_simp
  refine ⟨R,?_⟩
  unfold c;rw [R,show 1+(sinh v)^2=(cosh v)^2 by linarith [Real.cosh_sq_sub_sinh_sq v],Real.sqrt_sq (Real.cosh_pos _).le]

theorem center_exact {q v : ℝ} (Q : 0<q) (B : |sinh v|≤q) (t : ℝ) :
    read4 (atRadius q v t)=rot4 (ratio q*t) t (cosh v) (sinh v) :=by
  rw [atRadius,X,read_frame,(actual_radius Q B).1,(actual_radius Q B).2]
  have k:=(kappa_pos Q).ne'
  congr 1 <;> (try unfold omega) <;> field_simp

theorem center_limit (v t : ℝ) (i : Fin 4) :
    Tendsto (fun q=>read4 (atRadius q v t) i) atTop (𝓝 (homogeneous v t i)) := by
  have P:=omega_ratio_limit.mul_const t
  simp only [one_mul] at P
  have C:= (Real.continuous_cos.continuousAt.tendsto.comp P).const_mul (sinh v)
  have S:= (Real.continuous_sin.continuousAt.tendsto.comp P).const_mul (sinh v)
  have H : Tendsto (fun q=>rot4 (ratio q*t) t (cosh v) (sinh v) i) atTop (𝓝 (homogeneous v t i)) :=by
    fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact C
    · exact S
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop |sinh v|] with q Q B
  rw [center_exact Q B]

/-- Target-time and signed-radius coordinate tangent vectors on the same real sheet. -/
def centerTime (q v t : ℝ) :=frame 1 (ratio q) t 0 (cosh v) 0 (ratio q*sinh v)
def centerRad (q v t : ℝ) :=frame 1 (ratio q) t (sinh v) 0 (cosh v) 0

theorem center_metric (q v t : ℝ) :
    amb (centerTime q v t) (centerTime q v t)= -1+(sinh v/q)^2 ∧
    amb (centerTime q v t) (centerRad q v t)=0 ∧ amb (centerRad q v t) (centerRad q v t)=1 :=by
  simp only [centerTime,centerRad,frame_pair]
  refine ⟨?_,by ring,?_⟩
  · rw [div_pow]
    linear_combination (norm:=ring) (sinh v)^2*(ratio_sq q) - (Real.cosh_sq_sub_sinh_sq v)
  · linear_combination Real.cosh_sq_sub_sinh_sq v

end AdS5CFT4.Perturbative.GKP
#print axioms AdS5CFT4.Perturbative.GKP.center_limit
#print axioms AdS5CFT4.Perturbative.GKP.center_metric
