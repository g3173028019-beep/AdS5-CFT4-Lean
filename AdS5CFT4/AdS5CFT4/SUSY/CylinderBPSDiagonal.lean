import AdS5CFT4.SUSY.CylinderBPSPhase

/-! Actual simultaneous diagonal quotient of the rotating
half-BPS scalar phase data. The already checked Moduli.JointDiagonal
is reused as mathematics, now the momenta follow the same unitary
intertwiner from the exact BPS equations. This establishes the
finite-color unordered classical points including collisions; only
the regular stratum is treated as smooth in the phase analysis. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.CylinderBPS
open Moduli

abbrev Coord(N:ℕ):=Fin N→ℝ
def diag {N:ℕ}(x:Coord N):Color N:=Matrix.diagonal fun a=>(x a:ℂ)
def planePositions {N:ℕ}(x y:Coord N):Positions N:=fun a=>Fin.cases (x a) (Fin.cases (y a) (fun _=>0))
lemma plane_diag_eq {N:ℕ}(x y:Coord N):plane (diag x) (diag y)=diagonalScalars (planePositions x y):=by
 funext i
 refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>?_) k) i
 · rfl
 · rfl
 · change (0:Color N)=Matrix.diagonal (fun _=>0)
   simp
lemma diag_hermitian {N:ℕ}(x:Coord N):(diag x).IsHermitian:=Matrix.isHermitian_diagonal_iff.mpr fun i=>by simp [IsSelfAdjoint]
lemma diag_commute {N:ℕ}(x y:Coord N):Commute (diag x) (diag y):=Matrix.commute_diagonal _ _
theorem ordered_plane_iff {N:ℕ}(x y u v:Coord N):
 GaugeEquivalent (plane (diag x) (diag y)) (plane (diag u) (diag v))↔
 ∃σ:Equiv.Perm (Fin N),∀i,x (σ i)=u i∧y (σ i)=v i:=by
 rw [plane_diag_eq,plane_diag_eq,ordered_positions_gauge_iff]
 constructor
 · rintro ⟨σ,h⟩
   exact ⟨σ,fun i=>⟨congrFun (h i) 0,congrFun (h i) 1⟩⟩
 · rintro ⟨σ,h⟩
   refine ⟨σ,fun i=>?_⟩
   funext j
   refine Fin.cases (h i).1 (fun k=>Fin.cases (h i).2 (fun l=>rfl) k) j

theorem physical_diag {N:ℕ}{g:ℝ}(hg:g≠0){X P:Scalars N}(hx:HermitianScalars X)(h:energy g X P=charge X P):
 ∃x y:Coord N,∃U:Matrix.unitaryGroup (Fin N) ℂ,
 (∀i,X i*U.val=U.val*(plane (diag x) (diag y) i))∧
 (∀i,P i*U.val=U.val*(plane (-diag y) (diag x) i)):=by
 rcases (exact_bps hg hx P).mp h with ⟨rfl,hzero,hcomm⟩
 obtain ⟨z,U,H⟩:=simultaneous_real_spectrum hx hcomm
 refine ⟨fun a=>z a 0,fun a=>z a 1,U,?_,?_⟩
 · intro i
   refine Fin.cases (H 0) (fun k=>Fin.cases (H 1) (fun l=>?_) k) i
   rw [hzero l,plane_other,zero_mul,mul_zero]
 · intro i
   refine Fin.cases ?_ (fun k=>Fin.cases (H 0) (fun l=>?_) k) i
   · rw [rot_zero,plane_zero,neg_mul,mul_neg,H 1];rfl
   · rw [rot_other,plane_other,zero_mul,mul_zero]

theorem all_diagonal_bps {N:ℕ}{g:ℝ}(hg:g≠0)(x y:Coord N):
 energy g (plane (diag x) (diag y)) (plane (-diag y) (diag x))=
 charge (plane (diag x) (diag y)) (plane (-diag y) (diag x)):=
 plane_bps hg (diag_hermitian x) (diag_hermitian y) (diag_commute x y)

lemma pair_diag {N:ℕ}(x y:Coord N):pair (diag x) (diag y)=∑i,x i*y i:=by
 classical
 unfold pair diag
 apply Finset.sum_congr rfl
 intro i hi
 rw [Finset.sum_eq_single i]
 · simp
 · intro j hj ne
   simp [Matrix.diagonal_apply,ne]
 · simp
theorem diag_theta {N:ℕ}(x y u v:Coord N):
 reducedTheta (diag x) (diag y) (diag u) (diag v)=
 ∑i,(-y i*u i+x i*v i):=by
 unfold reducedTheta
 rw [pair_diag,pair_diag,←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
 simp [neg_mul]
theorem diag_omega {N:ℕ}(u v w z:Coord N):
 omega (diag u) (diag v) (diag w) (diag z)=2*∑i,(u i*z i-w i*v i):=by
 rw [omega_actual,pair_diag,pair_diag,Finset.sum_sub_distrib]
theorem diag_charge {N:ℕ}(x y:Coord N):
 charge (plane (diag x) (diag y)) (plane (-diag y) (diag x))=∑i,(x i^2+y i^2):=by
 rw [charge_actual,plane_zero,plane_one,plane_zero,plane_one,pair_neg_right,pair_diag,pair_diag,sub_neg_eq_add,←Finset.sum_add_distrib]
 simp [pow_two]
theorem diag_form_non_degenerate {N:ℕ}(u v:Coord N)
 (h:∀w z:Coord N,omega (diag u) (diag v) (diag w) (diag z)=0):u=0∧v=0:=by
 have A:=h 0 u
 have B:=h v 0
 rw [diag_omega] at A B
 simp at A B
 constructor
 · funext i
   have E:(∑j:Fin N,u j*u j)=0:=by linarith
   have F:= (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_self_nonneg (u j))).mp E i (Finset.mem_univ _)
   exact mul_self_eq_zero.mp F
 · funext i
   have E:(∑j:Fin N,v j*v j)=0:=by linarith
   have F:= (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_self_nonneg (v j))).mp E i (Finset.mem_univ _)
   exact mul_self_eq_zero.mp F
#print axioms ordered_plane_iff
#print axioms physical_diag
#print axioms diag_omega
#print axioms diag_charge
#print axioms diag_form_non_degenerate
end AdS5CFT4.SUSY.CylinderBPS
