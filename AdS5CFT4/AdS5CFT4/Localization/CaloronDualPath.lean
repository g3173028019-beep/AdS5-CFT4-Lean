import AdS5CFT4.Localization.CaloronConstituentAction
/-! Independent T-dual classical D0 worldline geometry for the
compactified N=4 Coulomb branch (Dorey hep-th/0011202 §2, Eq.12).
Use named physical inputs T-duality R̃=α'/R, g_s'=g_s√α'/R,
D0 mass 1/(g_s'√α'), gYM²=4πg_s and transverse x=2πα'Φ.
For six scalar differences v and lifted Wilson difference w
(including an integer winding), the genuine flat target length
is minimized by a straight lift. No monopole fluctuation measure
or 3d interacting IR dictionary is inferred. -/
noncomputable section
open Real MeasureTheory Finset Set
open scoped Interval
namespace AdS5CFT4.Localization.Caloron
abbrev DualSpace:=EuclideanSpace ℝ (Fin 6⊕Fin 1)
def dualCircumference(α L:ℝ):ℝ:=4*π^2*α/L
def dualString(gs α L:ℝ):ℝ:=2*π*gs*sqrt α/L
def D0mass(gs α L:ℝ):ℝ:=1/(dualString gs α L*sqrt α)
def scalarNorm(v:Fin 6→ℝ):ℝ:=∑i:Fin 6,(v i)^2
def pathDisplacement(α L:ℝ)(v:Fin 6→ℝ)(w:ℝ):DualSpace:=
  WithLp.toLp 2 (fun i=>match i with
    | Sum.inl j=>2*π*α*v j
    | Sum.inr _=>dualCircumference α L*w)

theorem displacement_normSq(α L:ℝ)(v:Fin 6→ℝ)(w:ℝ):
    ‖pathDisplacement α L v w‖^2=(2*π*α)^2*scalarNorm v+(dualCircumference α L*w)^2:=by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold pathDisplacement scalarNorm
  rw [Fintype.sum_sum_type]
  simp only [Fin.sum_univ_one,mul_pow,←mul_sum]

theorem target_mass{gs α L:ℝ}(G:0 < gs)(A:0 < α)(P:0 < L):
    D0mass gs α L=L/(2*π*gs*α):=by
  unfold D0mass dualString
  rw [div_mul_eq_mul_div,mul_assoc (2*π*gs),←sq,sq_sqrt A.le]
  field_simp [G.ne',A.ne',P.ne',pi_ne_zero]

theorem target_length{α L:ℝ}(A:0 < α)(P:0 < L)(v:Fin 6→ℝ)(w:ℝ):
    ‖pathDisplacement α L v w‖=(2*π*α/L)*sqrt (L^2*scalarNorm v+(2*π*w)^2):=by
  have S:0 ≤ scalarNorm v:=sum_nonneg (fun _ _=>sq_nonneg _)
  have Q:0 ≤ L^2*scalarNorm v+(2*π*w)^2:=by positivity
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
  calc
    _=(2*π*α)^2*scalarNorm v+(dualCircumference α L*w)^2:=displacement_normSq α L v w
    _=(2*π*α/L)^2*(L^2*scalarNorm v+(2*π*w)^2):=by
      unfold dualCircumference
      field_simp [P.ne'] <;>ring
    _=((2*π*α/L)*sqrt (L^2*scalarNorm v+(2*π*w)^2))^2:=by
      rw [mul_pow (2*π*α/L) (sqrt (L^2*scalarNorm v+(2*π*w)^2)),sq_sqrt Q]

def actionPath(gs α L:ℝ)(vel:ℝ→DualSpace):ℝ:=D0mass gs α L*
  (∫t in (0:ℝ)..1,‖vel t‖)

theorem path_minimal{gs α L:ℝ}(G:0 < gs)(A:0 < α)(P:0 < L)
    (v:Fin 6→ℝ)(w:ℝ)(γ vel:ℝ→DualSpace)
    (J:∀t∈uIcc (0:ℝ) 1,HasDerivAt γ (vel t) t)
    (V:IntervalIntegrable vel volume 0 1)(E:γ 1-γ 0=pathDisplacement α L v w):
    D0mass gs α L*‖pathDisplacement α L v w‖≤actionPath gs α L vel:=by
  have H:=intervalIntegral.norm_integral_le_integral_norm (f:=vel) (μ:=volume) (by norm_num:(0:ℝ)≤1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt J V,E] at H
  unfold actionPath
  apply mul_le_mul_of_nonneg_left H
  rw [target_mass G A P]
  positivity

theorem straight_path(gs α L:ℝ)(v:Fin 6→ℝ)(w:ℝ)(a:DualSpace):
    (∀t:ℝ,HasDerivAt (fun s:ℝ=>a+s • pathDisplacement α L v w) (pathDisplacement α L v w) t) ∧
    ((a+(1:ℝ) • pathDisplacement α L v w)-a=pathDisplacement α L v w) ∧
    actionPath gs α L (fun _=>pathDisplacement α L v w)=D0mass gs α L*‖pathDisplacement α L v w‖:=by
  refine ⟨?_,by simp,?_⟩
  · intro t
    simpa using ((hasDerivAt_id' t).smul_const (pathDisplacement α L v w)).const_add a
  · simp [actionPath]

def minAction(gs α L:ℝ)(v:Fin 6→ℝ)(w:ℝ):ℝ:=D0mass gs α L*‖pathDisplacement α L v w‖
theorem actual_min_action{gs α L:ℝ}(G:0 < gs)(A:0 < α)(P:0 < L)(v:Fin 6→ℝ)(w:ℝ):
    minAction gs α L v w=4*π/(4*π*gs)*sqrt (L^2*scalarNorm v+(2*π*w)^2):=by
  rw [minAction,target_mass G A P,target_length A P]
  field_simp [G.ne',A.ne',P.ne',pi_ne_zero]
  <;>ring

theorem constituent_path{n:ℕ}{gs α L:ℝ}(G:0 < gs)(A:0 < α)(P:0 < L)
    {μ:colors n→ℝ}(S:StrictMono μ)(W:μ (Fin.last n)<μ 0+1)(i:colors n)
    (R:(∫r in Ioi (0:ℝ),r^2*psDensity (higgsGap L μ i) r)=higgsGap L μ i):
    minAction gs α L (fun _:Fin 6=>0) (gap μ i)=constituentAction L (4*π*gs) μ i:=by
  rw [actual_min_action G A P,(constituent_bridge P.ne' (4*π*gs) μ i R).1]
  simp only [scalarNorm,Pi.zero_apply,zero_pow (by decide:(2:ℕ)≠0),sum_const_zero,mul_zero,zero_add]
  rw [sqrt_sq (by have H:=gap_pos S W i;positivity :0≤2*π*gap μ i)]
  ring

#print axioms displacement_normSq
#print axioms path_minimal
#print axioms actual_min_action
#print axioms constituent_path
end AdS5CFT4.Localization.Caloron
