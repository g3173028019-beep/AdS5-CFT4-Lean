import AdS5CFT4.Localization.DefectWeakColor
/-! Actual finite-color two real scalar Wick contractions of a local
quadratic trace with either another trace or two ordered fundamental
Wilson scalar endpoints. Subtract same-point normal-order contractions
only. The free covariance is the verified inverse traceless trace
pairing, not an independent fitted Casimir. -/
noncomputable section
open Finset
namespace AdS5CFT4.Localization.KonishiLine
open DefectWeak AdS5CFT4.Perturbative.NullCusp

def fourColor {N:ℕ}(ζ:ℝ):ℝ:=
  ∑i:Fin N,∑j:Fin N,∑k:Fin N,∑l:Fin N,col ζ i j k l*col ζ j i l k

theorem four_point {N:ℕ}(ζ:ℝ)(i j k l:Fin N):
    col ζ i j k l*col ζ j i l k=
      ((if l=i then if k=j then (1:ℝ) else 0 else 0)-
        2*ζ*(if l=i then if k=i then if j=i then 1 else 0 else 0 else 0)+
        ζ^2*(if l=k then if j=i then 1 else 0 else 0))/4:=by
  unfold col kδ
  split_ifs <;>subst_vars <;>simp_all <;>ring

theorem four_eval {N:ℕ}(ζ:ℝ):fourColor (N:=N) ζ=((N:ℝ)^2-2*ζ*N+ζ^2*N^2)/4:=by
  unfold fourColor
  simp only [four_point,←sum_div,sum_sub_distrib,sum_add_distrib,←mul_sum]
  simp [Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul]
  ring

def d(N:ℕ):ℝ:=(N:ℝ)^2-1
def localTraceColor (N:ℕ):ℝ:=2*fourColor (N:=N) (1/N)
def lineTraceColor (N:ℕ):ℝ:=localTraceColor N/N
theorem local_su{N:ℕ}(H:0<N):localTraceColor N=d N/2:=by
  unfold localTraceColor d
  rw [four_eval]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast H.ne']
  ring
theorem line_su{N:ℕ}(H:0<N):lineTraceColor N=cas N (1/N):=by
  unfold lineTraceColor
  rw [local_su H]
  unfold d cas
  field_simp [show (N:ℝ)≠0 by exact_mod_cast H.ne'] <;> ring

def δ6(i j:Fin 6):ℝ:=if i=j then 1 else 0
def flavor(w v:Fin 6→ℝ):ℝ:=∑i:Fin 6,∑j:Fin 6,w i*v j*δ6 i j^2
theorem flavor_eval(w v:Fin 6→ℝ):flavor w v=∑i,w i*v i:=by
  unfold flavor
  have E(i j:Fin 6):w i*v j*δ6 i j^2=if j=i then w i*v i else 0:=by
    unfold δ6;by_cases H:j=i
    · subst j;simp
    · simp [H,Ne.symm H]
  simp_rw [E]
  simp
def kon:Fin 6→ℝ:=fun _↦1
def bps:Fin 6→ℝ:=fun i↦(if i=5 then 1 else 0)-1/6
theorem protected_trace:∑i:Fin 6,bps i=0:=by norm_num [bps,Fin.sum_univ_succ]
theorem kon_norm:flavor kon kon=6:=by rw [flavor_eval];norm_num [kon]
theorem protected_norm:flavor bps bps=5/6:=by rw [flavor_eval];norm_num [bps,Fin.sum_univ_succ]
theorem protected_orth:flavor kon bps=0:=by rw [flavor_eval];simpa [kon] using protected_trace
theorem source_kon:kon 5=1:=rfl
theorem source_protected:bps 5=5/6:=by norm_num [bps]
#print axioms four_eval
#print axioms local_su
#print axioms line_su
#print axioms protected_norm
end AdS5CFT4.Localization.KonishiLine
