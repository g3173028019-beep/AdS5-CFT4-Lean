import AdS5CFT4.Localization.WilsonOpenChain
/-! The actual half-BPS Wilson chain standing waves obey both
physical reflective endpoints at arbitrary positive length,
including the trivial zero mode. The interior dispersion is
derived from the literal permutation operator. -/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.WilsonOpen

def momentum(n:ℕ)(r:Fin (n+1)):ℝ:=(r.val:ℝ)*π/((n:ℝ)+1)
def extended(p:ℝ)(j:ℤ):ℝ:=cos (p*((j:ℝ)+1/2))
def standing(n:ℕ)(r:Fin (n+1)):Fin (n+1)→ℝ:=lift n (extended (momentum n r))
def band(p:ℝ):ℝ:=2-2*cos p

theorem momentum_bounds(n:ℕ)(r:Fin (n+1)):0 ≤ momentum n r ∧ momentum n r < π:=by
  constructor
  · unfold momentum;positivity
  · have H:(r.val:ℝ)<(n:ℝ)+1:=by exact_mod_cast r.isLt
    unfold momentum
    apply (div_lt_iff₀ (show (0:ℝ)<n+1 by positivity)).2
    nlinarith [mul_lt_mul_of_pos_right H pi_pos]

theorem momentum_period(n:ℕ)(r:Fin (n+1)):
    momentum n r*((n:ℝ)+1)=(r.val:ℝ)*π:=by unfold momentum;field_simp

theorem left_ghost(p:ℝ):extended p (-1)=extended p 0:=by
  unfold extended
  norm_num
theorem right_ghost(n:ℕ)(r:Fin (n+1)):
    extended (momentum n r) ((n:ℤ)+1)=extended (momentum n r) (n:ℤ):=by
  let p:=momentum n r
  change extended p ((n:ℤ)+1)=extended p (n:ℤ)
  unfold extended
  push_cast
  rw [show p*((n:ℝ)+1+1/2)=p*((n:ℝ)+1)+p/2 by ring,
    show p*((n:ℝ)+1/2)=p*((n:ℝ)+1)-p/2 by ring,
    show p*((n:ℝ)+1)=((r.val:ℝ)*π) from momentum_period n r,cos_add,cos_sub,sin_nat_mul_pi]
  ring

theorem full_recurrence(p:ℝ)(j:ℤ):
    (extended p j-extended p (j+1))+(extended p j-extended p (j-1))=band p*extended p j:=by
  unfold extended band
  push_cast
  rw [show p*((j:ℝ)+1+1/2)=p*((j:ℝ)+1/2)+p by ring,
      show p*((j:ℝ)-1+1/2)=p*((j:ℝ)+1/2)-p by ring,cos_add,cos_sub]
  ring

theorem actual_eigen(n:ℕ)(r:Fin (n+1))(i:Fin (n+1)):
    ham (standing n r) i=band (momentum n r)*standing n r i:=by
  unfold standing
  rw [actual_path]
  change (if i.val<n then extended (momentum n r) (i.val:ℤ)-
      extended (momentum n r) ((i.val:ℤ)+1) else 0)+
    (if 0 < i.val then extended (momentum n r) (i.val:ℤ)-
      extended (momentum n r) ((i.val:ℤ)-1) else 0)=_
  have R:(if i.val<n then extended (momentum n r) (i.val:ℤ)-
      extended (momentum n r) ((i.val:ℤ)+1) else 0)=
      extended (momentum n r) (i.val:ℤ)-extended (momentum n r) ((i.val:ℤ)+1):=by
    by_cases H:i.val < n
    · rw [if_pos H]
    · rw [if_neg H,show i.val=n by have:=i.isLt;omega,right_ghost]
      ring
  have L:(if 0 < i.val then extended (momentum n r) (i.val:ℤ)-
      extended (momentum n r) ((i.val:ℤ)-1) else 0)=
      extended (momentum n r) (i.val:ℤ)-extended (momentum n r) ((i.val:ℤ)-1):=by
    by_cases H:0 < i.val
    · rw [if_pos H]
    · rw [if_neg H,show i.val=0 by omega]
      norm_num
      rw [left_ghost,sub_self]
  rw [R,L,full_recurrence]
  rfl

theorem band_sine(p:ℝ):band p=4*sin (p/2)^2:=by
  unfold band
  rw [show p=2*(p/2) by ring,cos_two_mul]
  have H:=sin_sq_add_cos_sq (p/2)
  rw [show 2*(p/2)/2=p/2 by ring]
  nlinarith

theorem standing_nonzero(n:ℕ)(r:Fin (n+1)):0<standing n r 0:=by
  unfold standing lift extended
  norm_num
  have H:=momentum_bounds n r
  apply cos_pos_of_mem_Ioo
  constructor <;> nlinarith [pi_pos,H.1,H.2]

theorem distinct_band(n:ℕ){r s:Fin (n+1)}(H:r<s):band (momentum n r) < band (momentum n s):=by
  have E:momentum n r < momentum n s:=by
    unfold momentum
    apply (div_lt_div_iff_of_pos_right (show (0:ℝ)<n+1 by positivity)).2
    apply mul_lt_mul_of_pos_right _ pi_pos
    exact_mod_cast H
  have R:=momentum_bounds n r
  have S:=momentum_bounds n s
  unfold band
  linarith [strictAntiOn_cos ⟨R.1,R.2.le⟩ ⟨S.1,S.2.le⟩ E]

def anomalous(lam:ℝ)(n:ℕ)(r:Fin (n+1)):ℝ:=lam/(2*π^2)*sin (momentum n r/2)^2
theorem actual_anomalous(lam:ℝ)(n:ℕ)(r:Fin (n+1))(i:Fin (n+1)):
    lam/(8*π^2)*ham (standing n r) i=anomalous lam n r*standing n r i:=by
  rw [actual_eigen,band_sine,anomalous]
  ring

#print axioms actual_eigen
#print axioms distinct_band
#print axioms actual_anomalous
end AdS5CFT4.Localization.WilsonOpen
