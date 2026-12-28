import AdS5CFT4.SUSY.DISLeadingTwist
/-! Global even-spin slope inequalities from the actual adjacent
Nachtmann read. The discrete spin variable is s=s₀+2n; dividing slopes
by two gives exactly the physical spin chord inequality (2.13)
of arXiv:1212.4103. -/
noncomputable section
namespace AdS5CFT4.SUSY.DIS
open Real Filter
open scoped Topology

def twistStep{D:ForwardRead}(L:LeadingRead D)(n:ℕ):ℝ:=L.tau (n+1)-L.tau n

theorem actual_DIS_twist_monotone(D:ForwardRead)(L:LeadingRead D):Monotone L.tau:=
  monotone_nat_of_le_succ (actual_DIS_nachtmann_adjacent D L)

theorem actual_DIS_twist_step_antitone(D:ForwardRead)(L:LeadingRead D):Antitone (twistStep L):=by
  apply antitone_nat_of_succ_le
  intro n
  exact actual_DIS_nachtmann_curvature D L n

lemma actual_twist_step_sum{D:ForwardRead}(L:LeadingRead D)(i n:ℕ):
    (∑r∈Finset.range n,twistStep L (i+r))=L.tau (i+n)-L.tau i:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,ih]
    unfold twistStep
    rw [show i+(n+1)=i+n+1 by omega]
    ring

theorem actual_DIS_nachtmann_chord_cross(D:ForwardRead)(L:LeadingRead D)(i a b:ℕ):
    (L.tau (i+a+b)-L.tau i)*(a:ℝ)≤(L.tau (i+a)-L.tau i)*((a:ℝ)+b):=by
  have P:=actual_DIS_twist_step_antitone D L
  have E:(a:ℝ)*twistStep L (i+a)≤L.tau (i+a)-L.tau i:=by
    rw [←actual_twist_step_sum L i a]
    calc
      _=∑r∈Finset.range a,twistStep L (i+a):=by simp
      _≤_:=Finset.sum_le_sum fun r hr=>P (by have H:=Finset.mem_range.mp hr;omega)
  have F:L.tau (i+a+b)-L.tau (i+a)≤(b:ℝ)*twistStep L (i+a):=by
    rw [←actual_twist_step_sum L (i+a) b]
    calc
      _≤∑r∈Finset.range b,twistStep L (i+a):=
        Finset.sum_le_sum fun r _=>P (by omega)
      _=_:=by simp
  have U:=mul_le_mul_of_nonneg_right E (show 0≤(b:ℝ) by positivity)
  have V:=mul_le_mul_of_nonneg_right F (show 0≤(a:ℝ) by positivity)
  nlinarith only [U,V]

theorem actual_DIS_nachtmann_chord(D:ForwardRead)(L:LeadingRead D)(i j k:ℕ)(IJ:i<j)(JK:j<k):
    (L.tau k-L.tau i)/((2:ℝ)*(k-i:ℕ))≤(L.tau j-L.tau i)/((2:ℝ)*(j-i:ℕ)):=by
  let a:=j-i
  let b:=k-j
  have A:0<(a:ℝ):=by dsimp [a];exact_mod_cast Nat.sub_pos_of_lt IJ
  have B:0<(b:ℝ):=by dsimp [b];exact_mod_cast Nat.sub_pos_of_lt JK
  have E:i+a=j:=by dsimp [a];omega
  have F:i+a+b=k:=by dsimp [a,b];omega
  have G:k-i=a+b:=by dsimp [a,b];omega
  have J:=actual_DIS_nachtmann_chord_cross D L i a b
  rw [E,show j+b=k by dsimp [b];omega] at J
  rw [G,Nat.cast_add]
  change (L.tau k-L.tau i)/(2*((a:ℝ)+b))≤(L.tau j-L.tau i)/(2*(a:ℝ))
  apply (div_le_div_iff₀ (by positivity :0<2*((a:ℝ)+b)) (by positivity :0<2*(a:ℝ))).mpr
  nlinarith only [J]

theorem actual_DIS_flat_twist_coefficient(D:ForwardRead)(L:LeadingRead D)(n:ℕ)
    (H:L.tau (n+1)=L.tau n):L.coefficient (n+1)≤L.coefficient n:=by
  have E:L.exponent (n+1)=L.exponent n:=by unfold LeadingRead.exponent;rw [H]
  apply le_of_tendsto_of_tendsto (L.asymptotic (n+1)) (L.asymptotic n)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with Q Q0
  change Q^(L.exponent (n+1))*D.read (n+1) Q≤Q^(L.exponent n)*D.read n Q
  rw [E]
  exact mul_le_mul_of_nonneg_left (actual_forward_decreasing D Q Q0 n) (rpow_nonneg Q0.le _)

#print axioms actual_DIS_twist_monotone
#print axioms actual_DIS_nachtmann_chord
#print axioms actual_DIS_flat_twist_coefficient
end AdS5CFT4.SUSY.DIS
