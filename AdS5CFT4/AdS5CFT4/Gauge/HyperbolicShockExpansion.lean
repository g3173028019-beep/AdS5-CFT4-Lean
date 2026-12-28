import AdS5CFT4.Gauge.HyperbolicShockShell
import AdS5CFT4.Gauge.HyperbolicShockKruskal
/-! Original trace of the null extrinsic curvature for the two
embeddings (0,V,x) and (0,V+j(x),x) across the true H3 horizon.
Intrinsic horospherical Γ contributes +2∂_s j in the trace.
No distributional Einstein product is required for this null
junction; source/stress junction prescription remains input. -/
noncomputable section
namespace AdS5CFT4.Gauge.HyperbolicShock
open AdS5CFT4.Moduli.Black Real
open Ix
open scoped BigOperators
def accel (A B Ap Bp V s:ℝ)(g:Fin 3→ℝ)(D:Fin 3→Fin 3→ℝ)(i j:Fin 3)(k:Ix):ℝ:=
  (if k=r then D i j else 0)+sum5 (fun a=>sum5 (fun b=>gamma A B Ap Bp V s k a b*tangent g i a*tangent g j b))
def form(A B Ap Bp V s:ℝ)(g:Fin 3→ℝ)(D:Fin 3→Fin 3→ℝ)(i j:Fin 3):ℝ:=
  -sum5 (fun k=>normal A B s g k*accel A B Ap Bp V s g D i j k)
def expansion(A B Ap Bp V s:ℝ)(g:Fin 3→ℝ)(D:Fin 3→Fin 3→ℝ):ℝ:=
  ∑i:Fin 3,form A B Ap Bp V s g D i i/(B*diagH s i)
set_option maxHeartbeats 800000 in
theorem embedded_diag {A B:ℝ}(a:A≠0)(b:B≠0)(Ap Bp V s:ℝ)(g:Fin 3→ℝ)(D:Fin 3→Fin 3→ℝ)(i:Fin 3)(k:Ix):
    accel A B Ap Bp V s g D i i k=
      match k with
      | r=>D i i-V*Bp*diagH s i/(2*A)
      | x j=>if j=0 ∧ i≠0 then -exp (2*s) else 0
      | v=>0:=by
  fin_cases i <;>cases k <;>simp [accel,sum5,gamma,dCov,cov,inv,tangent,diagH,diagSlope,Fin.sum_univ_three]
  all_goals try split_ifs <;>subst_vars
  all_goals try norm_num
  all_goals try field_simp [a,b,(exp_pos (2*s)).ne'] <;>ring
theorem form_diag {A B:ℝ}(a:A≠0)(b:B≠0)(Ap Bp V s:ℝ)(g:Fin 3→ℝ)(D:Fin 3→Fin 3→ℝ)(i:Fin 3):
    form A B Ap Bp V s g D i i=D i i-V*Bp*diagH s i/(2*A)+(if i=0 then 0 else exp (2*s)*g 0):=by
  unfold form
  simp_rw [embedded_diag a b]
  simp [sum5,normal,Fin.sum_univ_three]
  split_ifs <;>ring
theorem original_jump {A B:ℝ}(a:A≠0)(b:B≠0)(Ap Bp V s j:ℝ)(g:Fin 3→ℝ)(D:Fin 3→Fin 3→ℝ):
    expansion A B Ap Bp (V+j) s g D-expansion A B Ap Bp V s 0 0=
      ((∑i:Fin 3,D i i/diagH s i)+2*g 0-3*Bp/(2*A)*j)/B:=by
  unfold expansion
  simp_rw [form_diag a b]
  norm_num [Fin.sum_univ_three,diagH]
  field_simp [a,b,(exp_pos (2*s)).ne'] <;>ring
theorem physical_jump {h:ℝ}(d:Domain h)(Ap V s j:ℝ)(g:Fin 3→ℝ)(D:Fin 3→Fin 3→ℝ):
    expansion (nullCoef d 0) (warp d 0) Ap (deriv (warp d) 0) (V+j) s g D-
      expansion (nullCoef d 0) (warp d 0) Ap (deriv (warp d) 0) V s 0 0=
        ((∑i:Fin 3,D i i/diagH s i)+2*g 0-3*(2*h^2-1)*j)/h^2:=by
  obtain ⟨A,B,C⟩:=horizon_data d
  have an:nullCoef d 0≠0:=by rw [A];exact neg_ne_zero.mpr (inv_ne_zero (kap_pos d).ne')
  have bn:warp d 0≠0:=by rw [B];exact pow_ne_zero _ d.hp.ne'
  rw [original_jump an bn,show 3*deriv (warp d) 0/(2*nullCoef d 0)=3*(2*h^2-1) from actual_screen d,B]
#print axioms form_diag
#print axioms original_jump
#print axioms physical_jump
end AdS5CFT4.Gauge.HyperbolicShock
