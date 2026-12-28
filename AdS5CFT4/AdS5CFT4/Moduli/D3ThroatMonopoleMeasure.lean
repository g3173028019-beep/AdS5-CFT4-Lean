import AdS5CFT4.Moduli.D3MultiScalarGeometry
import AdS5CFT4.Moduli.D3FiniteFlux
import AdS5CFT4.Moduli.D3ShellMean
noncomputable section
namespace AdS5CFT4.Moduli.ThroatMonopole
open Real Finset Filter Set MeasureTheory Matrix
open scoped Topology BigOperators
open Multi Multi.StaticScalar Multi.Shell
abbrev Mat(K:ℕ):=Matrix (Fin K) (Fin K) ℝ
def Small {K:ℕ}(P:Fin K→D3Transverse)(r:ℝ):Prop:=∀i j,i≠j→2*r<‖P j-P i‖
def G {K:ℕ}(P:Fin K→D3Transverse):Mat K:=fun i j=>if i=j then 0 else 1/‖P j-P i‖^4
lemma off_radius {K:ℕ}(P:Fin K→D3Transverse){r:ℝ}(rp:0<r)(sm:Small P r)(i j:Fin K):r≠‖P j-P i‖:=by
 by_cases E:i=j
 · subst j;simp [rp.ne']
 · exact ne_of_lt (by have H:=sm i j E;linarith)
lemma on_sphere_regular {K:ℕ}(P:Fin K→D3Transverse){r:ℝ}(rp:0<r)(sm:Small P r)(i:Fin K)(ω:FiveSphere)(j:Fin K):P i+r•ω.val≠P j:=by
 intro E
 have D:P j-P i=r•ω.val:=by rw [←E];abel
 have H:‖P j-P i‖=r:=by rw [D,norm_smul,Real.norm_eq_abs,abs_of_pos rp,norm_eq_of_mem_sphere,mul_one]
 exact off_radius P rp sm i j H.symm
/-- Signed monopole superposition of scalar probe sources on fixed
positive D3 warp; true static KG, not background RR charge. -/
theorem true_static_probe {K:ℕ}(kp:0<K)(h:ℝ)(hp:0≤h)(P:Fin K→D3Transverse)(Q c:Fin K→ℝ)(qp:∀i,0<Q i)
 {y:D3Transverse}(hy:y∈regular P):bulkKG h P Q (grad P c) y=0:=by
 have R:∀a,y≠P a:=by intro a E;exact hy ⟨a,E.symm⟩
 rw [actual_static_operator kp h hp P Q qp (grad P c) (hess P c) hy (fun i j=>d_grad P c y R i j),zero_hess_trace P c y R,zero_div]
lemma gradient_normal {K:ℕ}(P:Fin K→D3Transverse)(c:Fin K→ℝ)(y v:D3Transverse):
 (∑i:Fin 6,v i*grad P c y i)=∑a:Fin K,(-4*c a)*transverseDot (y-P a) v/(transverseSq (y-P a))^3:=by
 unfold grad gd dr transverseDot
 simp_rw [mul_sum]
 rw [sum_comm]
 apply sum_congr rfl;intro a _
 rw [sum_div]
 apply sum_congr rfl;intro i _;ring
/-- Genuine angular normal contraction of density-weighted scalar flux. -/
def scalarFlux {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q c:Fin K→ℝ)(r:ℝ)(i:Fin K):ℝ:=
 ∫ω:FiveSphere,(-r^5)*(∑a:Fin 6,ω.val a*bulkFlux h P Q (grad P c) (P i+r•ω.val) a) ∂sphereMeasure
theorem true_flux_identity {K:ℕ}(kp:0<K)(h:ℝ)(hp:0≤h)(P:Fin K→D3Transverse)(Q c:Fin K→ℝ)(qp:∀i,0<Q i)
 {r:ℝ}(rp:0<r)(sm:Small P r)(i:Fin K):scalarFlux h P Q c r i=fluxAround 1 0 P c (P i) r:=by
 unfold scalarFlux fluxAround
 apply integral_congr_ae;filter_upwards [] with ω
 have reg:=on_sphere_regular P rp sm i ω
 have Y:P i+r•ω.val∈regular P:=by
   intro E;rcases E with ⟨j,hj⟩;exact reg j hj.symm
 have p:0<multiWarp h P Q (P i+r•ω.val):=multiWarp_positive kp hp P Q qp _ Y
 simp_rw [bulkFlux,true_flux p]
 rw [gradient_normal,(actual_multidir 0 P c (P i+r•ω.val) ω.val reg).deriv,div_one]
theorem actual_monopole_flux {K:ℕ}(kp:0<K)(h:ℝ)(hp:0≤h)(P:Fin K→D3Transverse)(Q c:Fin K→ℝ)(qp:∀i,0<Q i)
 {r:ℝ}(rp:0<r)(sm:Small P r)(i:Fin K):scalarFlux h P Q c r i=4*π^3*c i:=by
 rw [true_flux_identity kp h hp P Q c qp rp sm i,actual_finite_multicentre_flux 1 0 P c (P i) rp (off_radius P rp sm i),div_one]
 have E(j:Fin K):(if ‖P j-P i‖<r then c j else 0)=(if j=i then c i else 0):=by
   by_cases H:j=i
   · subst j;simp [rp]
   · have D:r<‖P j-P i‖:=by have J:=sm i j (Ne.symm H);linarith
     simp [H,not_lt_of_ge D.le]
 simp_rw [E]
 simp
/-- Actual normalised round angular average, not a constant pointwise
Dirichlet datum of the full PDE. -/
def mean {K:ℕ}(P:Fin K→D3Transverse)(c:Fin K→ℝ)(r:ℝ)(i:Fin K):ℝ:=
 (∫ω:FiveSphere,multiWarp 0 P c (P i+r•ω.val) ∂sphereMeasure)/π^3
theorem actual_mean_response {K:ℕ}(P:Fin K→D3Transverse)(c:Fin K→ℝ){r:ℝ}(rp:0<r)(sm:Small P r)(i:Fin K):
 mean P c r i=c i/r^4+(G P).mulVec c i:=by
 have E:(fun ω:FiveSphere=>multiWarp 0 P c (P i+r•ω.val))=
     fun ω=>multiWarp 0 (fun j=>P j-P i) c (r•ω.val):=by
   funext ω;unfold multiWarp
   rw [zero_add,zero_add]
   apply sum_congr rfl;intro j _
   rw [show P i+r•ω.val-P j=r•ω.val-(P j-P i) by abel]
 unfold mean
 rw [E,(actual_multicentre_shell_mean 0 (fun j=>P j-P i) c rp).2,zero_add,mul_div_cancel_left₀ _ (pow_ne_zero 3 pi_ne_zero)]
 have D(j:Fin K):c j/(max r ‖P j-P i‖)^4=
     (if j=i then c i/r^4 else 0)+G P i j*c j:=by
   by_cases H:j=i
   · subst j;simp [G,max_eq_left rp.le]
   · have S:r≤‖P j-P i‖:=by have J:=sm i j (Ne.symm H);linarith
     simp [G,H,Ne.symm H,max_eq_right S] <;>ring
 simp_rw [D,sum_add_distrib]
 simp [Matrix.mulVec,dotProduct]
#print axioms true_static_probe
#print axioms true_flux_identity
#print axioms actual_monopole_flux
#print axioms actual_mean_response
end AdS5CFT4.Moduli.ThroatMonopole
