import AdS5CFT4.Perturbative.NullPolygonWardFiniteSCT
/-! Use the *exact* null-preserving special conformal path
for the homogeneous physical Ward constraint. It has the same
log-coordinate differential as the polynomial tangent path. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullPolygonWard

def sctVertices(b:Vec)(x:Fin 5→Vec)(t:ℝ):Fin 5→Vec:=fun i=>sct b (x i) t

theorem sct_origin(b x:Vec):sct b x 0=x:=by
  funext i;simp [sct,den]

theorem sct_five_jet(b:Vec)(x:Fin 5→Vec)(N:∀i,dist2 (x i) (x (i+2))≠0):
    HasDerivAt (fun t=>fiveLog (sctVertices b x t)) (fiveWeight b x) 0:=
  hasDerivAt_pi.mpr (fun i=>sct_log_jet b _ _ (N i))

set_option maxHeartbeats 800000 in
theorem physical_zero_log_derivative(x:Fin 5→Vec)(A:AffineIndependent ℝ x)
    (N:∀i,dist2 (x i) (x (i+2))≠0)
    (R:LogFive→ℝ)(d:LogFive→L[ℝ]ℝ)(H:HasFDerivAt R d (fiveLog x))
    (K:∀b:Vec,HasDerivAt (fun t=>R (fiveLog (sctVertices b x t))) 0 0)
    (D:HasDerivAt (fun t=>R (fiveLog (fiveDil x t))) 0 0):d=0:=by
  refine zero_log_derivative x A N R d H ?_ D
  intro b
  have E:fiveLog (sctVertices b x 0)=fiveLog x:=by
    funext i;simp [fiveLog,sctVertices,sct_origin]
  have T:HasFDerivAt R d (fiveLog (sctVertices b x 0)):=by rw [E];exact H
  have V: d (fiveWeight b x)=0:= (T.comp_hasDerivAt 0 (sct_five_jet b x N)).unique (K b)
  have E':fiveLog (vertexPath b x 0)=fiveLog x:=by
    funext i;simp [fiveLog,vertexPath,path_zero]
  have T':HasFDerivAt R d (fiveLog (vertexPath b x 0)):=by rw [E'];exact H
  convert T'.comp_hasDerivAt 0 (logFive_path_jet b x N) using 1 <;> first | rfl | exact V.symm

#print axioms physical_zero_log_derivative
end AdS5CFT4.Perturbative.NullPolygonWard
