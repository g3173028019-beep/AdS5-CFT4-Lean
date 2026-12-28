import AdS5CFT4.Localization.D5Latitude
/-! One D5 and one NS5 stack, fixed integer linking data represented
by positive real multiplicities p,q and v=√g>0. Eq.(7.4)–(7.7)
of 2612.17536 supplies the flux identification; actual existence
and uniqueness of both positive pole positions follows from
one compact monotone angular equation, including exact endpoint
range. No chosen numerical saddle or assumed invertibility. -/
noncomputable section
open Real Set
namespace AdS5CFT4.Localization.BoundaryShape

def denLink(c d θ:ℝ):ℝ:=c*sin θ+d*cos θ
def poleL(n c d θ:ℝ):ℝ:=n*sin θ/denLink c d θ
def poleK(n c d θ:ℝ):ℝ:=n*cos θ/denLink c d θ
def link1(n p q v θ:ℝ):ℝ:=v*poleL n (v*p) (q/v) θ+2*q/π*θ
theorem sin_cos_nonneg{θ:ℝ}(H:θ∈Icc 0 (π/2)):0≤sin θ ∧0≤cos θ:=by
  exact ⟨sin_nonneg_of_nonneg_of_le_pi H.1 (by linarith [H.2,pi_pos]),cos_nonneg_of_mem_Icc ⟨by linarith [H.1,pi_pos],H.2⟩⟩
theorem den_pos{c d θ:ℝ}(C:0<c)(D:0<d)(H:θ∈Icc 0 (π/2)):0<denLink c d θ:=by
  obtain ⟨S,T⟩:=sin_cos_nonneg H
  unfold denLink
  by_cases E:sin θ=0
  · have P:0<cos θ:=by nlinarith [sin_sq_add_cos_sq θ]
    rw [E,mul_zero,zero_add];exact mul_pos D P
  · exact add_pos_of_pos_of_nonneg (mul_pos C (lt_of_le_of_ne S (Ne.symm E))) (mul_nonneg D.le T)
theorem den_D(c d θ:ℝ):HasDerivAt (denLink c d) (c*cos θ-d*sin θ) θ:=by
  unfold denLink
  convert ((hasDerivAt_sin θ).const_mul c).add ((hasDerivAt_cos θ).const_mul d) using 1
  ring
theorem poleL_D{n c d θ:ℝ}(C:0<c)(D:0<d)(H:θ∈Icc 0 (π/2)):
    HasDerivAt (poleL n c d) (n*d/(denLink c d θ)^2) θ:=by
  have E:=den_pos C D H
  unfold poleL
  apply (((hasDerivAt_sin θ).const_mul n).div (den_D c d θ) E.ne').congr_deriv
  field_simp [E.ne']
  unfold denLink
  linear_combination n*d*(sin_sq_add_cos_sq θ)
theorem link1_D{n p q v θ:ℝ}(P:0<p)(Q:0<q)(V:0<v)(H:θ∈Icc 0 (π/2)):
    HasDerivAt (link1 n p q v) (v*(n*(q/v)/(denLink (v*p) (q/v) θ)^2)+2*q/π) θ:=by
  unfold link1
  convert ((poleL_D (mul_pos V P) (div_pos Q V) H (n:=n)).const_mul v).add ((hasDerivAt_id' θ).const_mul (2*q/π)) using 1
  simp
theorem link1_mono{n p q v:ℝ}(N:0<n)(P:0<p)(Q:0<q)(V:0<v):StrictMonoOn (link1 n p q v) (Icc 0 (π/2)):=by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun θ H↦(link1_D P Q V H (n:=n)).continuousAt.continuousWithinAt)
  intro θ H
  rw [interior_Icc] at H
  have E:=den_pos (mul_pos V P) (div_pos Q V) ⟨H.1.le,H.2.le⟩
  rw [(link1_D P Q V ⟨H.1.le,H.2.le⟩ (n:=n)).deriv]
  positivity

theorem link_left(n p q v:ℝ):link1 n p q v 0=0:=by simp [link1,poleL,denLink]
theorem link_right(n:ℝ){p v:ℝ}(P:0<p)(V:0<v)(q:ℝ):link1 n p q v (π/2)=n/p+q:=by
  unfold link1 poleL denLink
  rw [sin_pi_div_two,cos_pi_div_two]
  field_simp [P.ne',V.ne',pi_ne_zero] <;> ring
theorem unique_angle{n p q v L:ℝ}(N:0<n)(P:0<p)(Q:0<q)(V:0<v)
    (H:0<L)(T:L<n/p+q):
    ∃!θ,θ∈Ioo 0 (π/2)∧link1 n p q v θ=L:=by
  have M:=link1_mono N P Q V
  have J:L∈Icc (link1 n p q v 0) (link1 n p q v (π/2)):=by
    rw [link_left,link_right n P V q];exact ⟨H.le,T.le⟩
  have C:ContinuousOn (link1 n p q v) (Icc 0 (π/2)):=fun θ H↦(link1_D P Q V H (n:=n)).continuousAt.continuousWithinAt
  obtain ⟨θ,S,E⟩:=intermediate_value_Icc (by positivity : (0:ℝ)≤π/2) C J
  have I:θ∈Ioo (0:ℝ) (π/2):=by
    constructor
    · exact lt_of_le_of_ne S.1 (fun Z↦by rw [←Z,link_left] at E;linarith)
    · exact lt_of_le_of_ne S.2 (fun Z↦by rw [Z,link_right n P V q] at E;linarith)
  refine ⟨θ,⟨I,E⟩,?_⟩
  intro x ⟨X,Y⟩
  exact M.injOn ⟨X.1.le,X.2.le⟩ S (Y.trans E.symm)

def fluxL(p q v l k:ℝ):ℝ:=v*l+2*q/π*arctan (l/k)
def fluxK(p q v l k:ℝ):ℝ:=k/v+2*p/π*arctan (k/l)
theorem angle_positions{n c d θ:ℝ}(N:0<n)(C:0<c)(D:0<d)(H:θ∈Ioo 0 (π/2)):
    0<poleL n c d θ ∧0<poleK n c d θ ∧
    c*poleL n c d θ+d*poleK n c d θ=n∧
    arctan (poleL n c d θ/poleK n c d θ)=θ:=by
  have E:=den_pos C D ⟨H.1.le,H.2.le⟩
  have S:0<sin θ:=sin_pos_of_pos_of_lt_pi H.1 (by linarith [H.2,pi_pos])
  have T:0<cos θ:=cos_pos_of_mem_Ioo ⟨by linarith [H.1,pi_pos],H.2⟩
  refine ⟨div_pos (mul_pos N S) E,div_pos (mul_pos N T) E,?_,?_⟩
  · unfold poleL poleK;field_simp [E.ne'];unfold denLink;ring
  · rw [show poleL n c d θ/poleK n c d θ=tan θ by unfold poleL poleK;rw [tan_eq_sin_div_cos];field_simp [N.ne',E.ne',T.ne'] <;> ring]
    exact arctan_tan (by linarith [H.1,pi_pos]) H.2

theorem physical_pole_exist{n p q v L:ℝ}(N:0<n)(P:0<p)(Q:0<q)(V:0<v)(H:0<L)(T:L<n/p+q):
    ∃l k:ℝ,0<l∧0<k∧(v*p)*l+(q/v)*k=n∧fluxL p q v l k=L∧fluxK p q v l k=(n-p*L+p*q)/q:=by
  obtain ⟨θ,⟨J,E⟩,_⟩:=unique_angle N P Q V H T
  obtain ⟨LP,KP,FL,A⟩:=angle_positions N (mul_pos V P) (div_pos Q V) J
  let l:=poleL n (v*p) (q/v) θ
  let k:=poleK n (v*p) (q/v) θ
  change arctan (l/k)=θ at A
  have B:arctan (k/l)=π/2-θ:=by
    rw [←show (l/k)⁻¹=k/l by field_simp [LP.ne',KP.ne'],arctan_inv_of_pos (div_pos LP KP),A]
  have F:fluxL p q v l k=L:=by unfold fluxL;rw [A];exact E
  refine ⟨l,k,LP,KP,FL,F,?_⟩
  have Z: p*fluxL p q v l k+q*fluxK p q v l k=n+p*q:=by
    unfold fluxL fluxK
    rw [A,B]
    calc
      _ = (v*p)*l+(q/v)*k+p*q := by field_simp [pi_ne_zero,V.ne'] <;> ring
      _ = _ := by rw [FL]
  rw [F] at Z
  apply (eq_div_iff Q.ne').mpr
  linarith
theorem positions_inverse{n c d l k:ℝ}(C:0<c)(D:0<d)(L:0<l)(K:0<k)
    (F:c*l+d*k=n):
    let θ:=arctan (l/k)
    θ∈Ioo 0 (π/2) ∧ poleL n c d θ=l ∧ poleK n c d θ=k:=by
  let θ:=arctan (l/k)
  change θ∈Ioo 0 (π/2) ∧ poleL n c d θ=l ∧ poleK n c d θ=k
  have J:θ∈Ioo 0 (π/2):=⟨arctan_pos.mpr (div_pos L K),arctan_lt_pi_div_two _⟩
  have E:=den_pos C D ⟨J.1.le,J.2.le⟩
  have S:0<cos θ:=cos_pos_of_mem_Ioo ⟨by linarith [J.1,pi_pos],J.2⟩
  have H:sin θ*k=cos θ*l:=by
    have T:tan θ=l/k:=tan_arctan _
    rw [tan_eq_sin_div_cos] at T
    field_simp [S.ne',K.ne'] at T
    linarith
  refine ⟨J,?_,?_⟩
  · unfold poleL
    apply (div_eq_iff E.ne').mpr
    unfold denLink
    linear_combination -(sin θ)*F+d*H
  · unfold poleK
    apply (div_eq_iff E.ne').mpr
    unfold denLink
    linear_combination -(cos θ)*F-c*H

theorem physical_pole_unique{n p q v L l k l' k':ℝ}(N:0<n)(P:0<p)(Q:0<q)(V:0<v)
    (LP:0<l)(KP:0<k)(LP':0<l')(KP':0<k')
    (E:(v*p)*l+(q/v)*k=n)(E':(v*p)*l'+(q/v)*k'=n)
    (F:fluxL p q v l k=L)(F':fluxL p q v l' k'=L):l=l'∧k=k':=by
  obtain ⟨J,A,B⟩:=positions_inverse (mul_pos V P) (div_pos Q V) LP KP E
  obtain ⟨J',A',B'⟩:=positions_inverse (mul_pos V P) (div_pos Q V) LP' KP' E'
  have M:=link1_mono N P Q V
  have T:link1 n p q v (arctan (l/k))=L:=by unfold link1;rw [A];exact F
  have T':link1 n p q v (arctan (l'/k'))=L:=by unfold link1;rw [A'];exact F'
  have H:=M.injOn ⟨J.1.le,J.2.le⟩ ⟨J'.1.le,J'.2.le⟩ (T.trans T'.symm)
  rw [H] at A B
  exact ⟨A.symm.trans A',B.symm.trans B'⟩

#print axioms unique_angle
#print axioms physical_pole_exist
#print axioms physical_pole_unique
end AdS5CFT4.Localization.BoundaryShape
