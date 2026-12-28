import AdS5CFT4.Protected.GiantBIEmbedVariation

/-! Contrast the standing same-axis Hopf solution with the genuine
two-axis circular one. The actual nonlinear DBI invariants yield
exactly zero interaction for this null electromagnetic wave at
every classical amplitude: E²=B² and E·B=0. The actual D,H and
all local equations are verified without expanding in amplitude. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantBI.Null
open GiantFluct AdS4CFT3.OneLoop.Frame
open AdS5CFT4.Moduli.D3BornInfeld
open Real Quaternion
open scoped Quaternion Classical

def constantBody(v:Vec):VecField:=fun i _=>(v i:ℂ)

lemma spatial_zero(v:Vec)(i j:Fin 3)(q:H):E i (constantBody v j) q=0:=by
 change fderiv ℝ (fun _:H=>(v j:ℂ)) q (frame i q)=0
 simp
lemma constant_curl(v:Vec):bodyCurl (constantBody v)=scaleVec 2 (constantBody v):=by
 funext i q
 fin_cases i <;>simp [bodyCurl,constantBody,cartCurl,spatial_zero,scaleVec] <;>ring
lemma constant_div(v:Vec)(q:H):bodyDiv (constantBody v) q=0:=by
 simp [bodyDiv,spatial_zero]
lemma constant_exterior(v:Vec):bodyExterior (constantBody v)=hodgeBody (constantBody (scale (-2) v)):=by
 rw [actual_exterior_hodge,constant_curl]
 congr 1
 funext i q
 simp [constantBody,scaleVec,scale]
lemma constant_codiff(v:Vec):bodyCodiff (hodgeBody (constantBody v))=constantBody (scale (-2) v):=by
 rw [actual_codiff_hodge (constantBody v) (fun i q=>differentiableAt_const _),constant_curl]
 funext i q
 simp [constantBody,scaleVec,scale]

def A(c t:ℝ):Vec:=![c*cos (2*t),c*sin (2*t),0]
def EE(c t:ℝ):Vec:=![-2*c*sin (2*t),2*c*cos (2*t),0]
def BB(c t:ℝ):Vec:=scale (-2) (A c t)

theorem null_fields(c t:ℝ):
 Moduli.D3BornInfeld.sq (EE c t)=4*c^2 ∧ Moduli.D3BornInfeld.sq (BB c t)=4*c^2 ∧ Moduli.D3BornInfeld.dot (EE c t) (BB c t)=0:=by
 unfold Moduli.D3BornInfeld.sq Moduli.D3BornInfeld.dot EE BB scale A
 simp
 constructor
 · linear_combination 4*c^2*(sin_sq_add_cos_sq (2*t))
 constructor
 · linear_combination 4*c^2*(sin_sq_add_cos_sq (2*t))
 · ring

theorem rad_read(c t:ℝ):radicand (EE c t) (BB c t)=1:=by
 unfold radicand D
 rw [(null_fields c t).1,(null_fields c t).2.1,(null_fields c t).2.2]
 ring

theorem all_responses(c t:ℝ):
 displacement (EE c t) (BB c t)=EE c t ∧ magneticForce (EE c t) (BB c t)=BB c t:=by
 constructor
 · funext i
   unfold displacement electricNumerator
   rw [rad_read,(null_fields c t).2.2]
   simp
 · funext i
   unfold magneticForce
   rw [rad_read,(null_fields c t).2.2]
   simp

theorem full_BI_variation(c t:ℝ)(u v:Vec):
 HasDerivAt (fun r=>lagrangian (path (EE c t) u r) (path (BB c t) v r))
  (Moduli.D3BornInfeld.dot (EE c t) u-Moduli.D3BornInfeld.dot (BB c t) v) 0:=by
 have H:=normalized_L_joint_jet (show 0<radicand (EE c t) (BB c t) by rw [rad_read];norm_num) u v
 rwa [(all_responses c t).1,(all_responses c t).2] at H

theorem energy_read(c t:ℝ):ham (displacement (EE c t) (BB c t)) (BB c t)=4*c^2:=by
 rw [(all_responses c t).1]
 unfold ham K D
 rw [(null_fields c t).1,(null_fields c t).2.1,(null_fields c t).2.2]
 rw [show (1+4*c^2)*(1+4*c^2)-0^2=(1+4*c^2)^2 by ring,sqrt_sq (by positivity)]
 ring

theorem original_potential(c t:ℝ)(i:Fin 3)(q:H):
 HasDerivAt (fun s=>constantBody (A c s) i q) (constantBody (EE c t) i q) t:=by
 have C:=(((hasDerivAt_id' t).const_mul (2:ℝ)).cos).const_mul c
 have S:=(((hasDerivAt_id' t).const_mul (2:ℝ)).sin).const_mul c
 fin_cases i
 · convert C.ofReal_comp using 1 <;>(try funext x) <;>simp [constantBody,A,EE] <;>push_cast <;>ring
 · convert S.ofReal_comp using 1 <;>(try funext x) <;>simp [constantBody,A,EE] <;>push_cast <;>ring
 · simpa [constantBody,A,EE] using hasDerivAt_const t (0:ℂ)

theorem original_timeE(c t:ℝ)(i:Fin 3)(q:H):
 HasDerivAt (fun s=>constantBody (EE c s) i q) (constantBody (scale (-4) (A c t)) i q) t:=by
 have C:=(((hasDerivAt_id' t).const_mul (2:ℝ)).sin).const_mul (-2*c)
 have S:=(((hasDerivAt_id' t).const_mul (2:ℝ)).cos).const_mul (2*c)
 fin_cases i
 · convert C.ofReal_comp using 1 <;>(try funext x) <;>simp [constantBody,A,EE,scale] <;>push_cast <;>ring
 · convert S.ofReal_comp using 1 <;>(try funext x) <;>simp [constantBody,A,EE,scale] <;>push_cast <;>ring
 · simpa [constantBody,A,EE,scale] using hasDerivAt_const t (0:ℂ)

theorem original_Euler(c t:ℝ)(i:Fin 3)(q:H):
 bodyDiv (constantBody (displacement (EE c t) (BB c t))) q=0 ∧
 deriv (fun s=>constantBody (displacement (EE c s) (BB c s)) i q) t+
 bodyCodiff (hodgeBody (constantBody (magneticForce (EE c t) (BB c t)))) i q=0:=by
 simp_rw [(all_responses c _).1,(all_responses c _).2,constant_codiff]
 refine ⟨constant_div _ _,?_⟩
 rw [(original_timeE c t i q).deriv]
 simp [constantBody,BB,scale]
 ring

theorem original_spatial_B(c t:ℝ):bodyExterior (constantBody (A c t))=hodgeBody (constantBody (BB c t)):=
 constant_exterior _

theorem poynting(c t:ℝ):cross (displacement (EE c t) (BB c t)) (BB c t)=![0,0,4*c^2]:=by
 rw [(all_responses c t).1]
 funext i
 fin_cases i <;>simp [cross,EE,BB,A,scale]
 linear_combination 4*c^2*(sin_sq_add_cos_sq (2*t))

#print axioms null_fields
#print axioms full_BI_variation
#print axioms original_Euler
#print axioms poynting
end AdS5CFT4.Protected.GiantBI.Null
