import AdS5CFT4.Protected.ExteriorSchur
import AdS5CFT4.Protected.NumberPrimaryNorm
/-! Finite-rank measurement in the actual heavy Schur state.  The norm
used here is the matrix Gaussian norm of every principal minor, not a
charge eigenvalue stipulated for an unspecified worldvolume state. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL
open Finset MvPolynomial Real
theorem minor_degree {N:ℕ} (s:Finset (Fin N)):(Exterior.minor s).IsHomogeneous s.card:=by
 rw [Exterior.minor,Matrix.det_apply']
 apply IsHomogeneous.sum;intro p _
 change IsHomogeneous ((((p.sign:ℤ):Exterior.Polys N)) * ∏i:s, X ((p i:Fin N),(i:Fin N))) _
 have k:=IsHomogeneous.prod univ (fun i:s=>(X ((p i:Fin N),(i:Fin N)) : Exterior.Polys N)) (fun _=>1)
   (fun i _=>isHomogeneous_X ℂ _)
 have k':IsHomogeneous (∏i:s,(X ((p i:Fin N),(i:Fin N)):Exterior.Polys N)) s.card:=by simpa using k
 simpa using (isHomogeneous_C (σ:=Exterior.Edge N) ((p.sign:ℤ):ℂ)).mul k'
theorem column_degree(N J:ℕ):(Exterior.column N J).IsHomogeneous J:=by
 apply IsHomogeneous.sum;intro s hs;exact (Finset.mem_powersetCard.mp hs).2 ▸ minor_degree s
theorem column_real {N J:ℕ}(h:J≤N):NumberPrimary.normalized (Exterior.column N J)=(J:ℝ)/(sqrt 2*N):=by
 rw [NumberPrimary.unit_insertion _ (column_degree N J) (fun z=>by have :=(Exterior.column_exclusion N J).mp z;omega)]
 simp [sqrt_mul (by norm_num : (0:ℝ)≤2),←sq,sqrt_sq (Nat.cast_nonneg N),Exterior.Edge]
end AdS5CFT4.Protected.GiantHHL
#print axioms AdS5CFT4.Protected.GiantHHL.column_real
