import AdS5CFT4.Perturbative.QSCShortCutContourMode
import AdS5CFT4.Perturbative.QSCShortCutBoundaryLimit

/-! Actual linear Fourier-mode short-cut inverse: both lateral limits
of the contour and the exact cut density polynomial. No assertion about
the unresolved coupled Pμ Riemann–Hilbert system. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.ShortCut
open Complex Real Set Filter
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def normalizedCutMode(g:ℝ)(u:ℂ)(k:ℕ):ℂ:=
  -(g:ℂ)/(2*Real.pi*I)*(∮ w in C(0,1),cutMode g u k w)

theorem actual_normalized_cut_mode(g:ℝ)(G:0<g){u:ℂ}(U:u∈slit g)(k:ℕ):
    normalizedCutMode g u k=((exterior g u)⁻¹)^(k+1):=by
  unfold normalizedCutMode
  rw [actual_short_cut_mode_contour g G U k]
  field_simp [Complex.ofReal_ne_zero.mpr G.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,I_ne_zero]

theorem actual_mode_upper(g c:ℝ)(G:0<g)(C:|c|<2*g)(k:ℕ):
    Tendsto (fun u=>normalizedCutMode g u k) (𝓝[upperSide] (c:ℂ))
      (𝓝 ((conj (upperRoot g c))^(k+1))):=by
  have Z:upperRoot g c≠0:=norm_pos_iff.mp (by rw [upperRoot_norm g c G C];norm_num)
  have T:=((actual_upper_limit g c G C).inv₀ Z).pow (k+1)
  rw [(true_cut_jump g c G C).2] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with u U
  have S:u∈slit g:=fun A=>(ne_of_gt (show 0<u.im from U)) A.1
  exact (actual_normalized_cut_mode g G S k).symm

theorem actual_mode_lower(g c:ℝ)(G:0<g)(C:|c|<2*g)(k:ℕ):
    Tendsto (fun u=>normalizedCutMode g u k) (𝓝[lowerSide] (c:ℂ))
      (𝓝 ((upperRoot g c)^(k+1))):=by
  have Z:conj (upperRoot g c)≠0:=norm_pos_iff.mp (by rw [Complex.norm_conj,upperRoot_norm g c G C];norm_num)
  have T:=((actual_lower_limit g c G C).inv₀ Z).pow (k+1)
  have E:(conj (upperRoot g c))⁻¹=upperRoot g c:=by rw [←(true_cut_jump g c G C).2,inv_inv]
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with u U
  have S:u∈slit g:=fun A=>(ne_of_lt (show u.im<0 from U)) A.1
  exact (actual_normalized_cut_mode g G S k).symm

def cutU:ℕ→ℝ→ℝ
  | 0,_ => 1
  | 1,t => 2*t
  | n+2,t => 2*t*cutU (n+1) t-cutU n t

theorem conjugate_root_sum(g c:ℝ):
    upperRoot g c+conj (upperRoot g c)=((2*(c/(2*g)):ℝ):ℂ):=by
  apply Complex.ext
  · change c/(2*g)+c/(2*g)=2*(c/(2*g));ring
  · change √(1-(c/(2*g))^2)+ -√(1-(c/(2*g))^2)=0;ring

theorem two_root_pow_recur(z w t:ℂ)(S:z+w=t)(M:z*w=1)(n:ℕ):
    w^(n+2)-z^(n+2)=t*(w^(n+1)-z^(n+1))-(w^n-z^n):=by
  rw [←S]
  simp only [pow_succ]
  linear_combination (z^n-w^n)*M

theorem actual_mode_density(g c:ℝ)(G:0<g)(C:|c|<2*g)(k:ℕ):
    (conj (upperRoot g c))^(k+1)-(upperRoot g c)^(k+1)=
      -(2*I*(√(1-(c/(2*g))^2):ℂ))*(cutU k (c/(2*g)):ℂ):=by
  let z:=upperRoot g c
  let w:=conj z
  let t:=c/(2*g)
  let d:ℂ:= -(2*I*(√(1-t^2):ℂ))
  have S:z+w=((2*t:ℝ):ℂ):=conjugate_root_sum g c
  have Z:z≠0:=norm_pos_iff.mp (by rw [show z=upperRoot g c by rfl,upperRoot_norm g c G C];norm_num)
  have M:z*w=1:=by rw [show w=z⁻¹ by exact (true_cut_jump g c G C).2.symm,mul_inv_cancel₀ Z]
  have D:w-z=d:=by
    have H: z-w= -d:=(true_cut_jump g c G C).1.trans (by dsimp [d,t];ring)
    linear_combination -H
  change w^(k+1)-z^(k+1)=d*(cutU k t:ℂ)
  induction k using Nat.strong_induction_on with
  | ind k IH =>
    cases k with
    | zero=>simp [cutU,D]
    | succ k=>
      cases k with
      | zero =>
        change w^2-z^2=d*(cutU 1 t:ℂ)
        rw [show w^2-z^2=(w-z)*(z+w) by ring,D,S]
        simp [cutU]
      | succ k =>
        have H1:=IH (k+1) (by omega)
        have H0:=IH k (by omega)
        change w^(k+3)-z^(k+3)=d*(cutU (k+2) t:ℂ)
        rw [two_root_pow_recur z w _ S M (k+1),H1,H0,cutU]
        push_cast
        ring

#print axioms actual_mode_upper
#print axioms actual_mode_lower
#print axioms actual_mode_density
end AdS5CFT4.Perturbative.QSC.ShortCut
