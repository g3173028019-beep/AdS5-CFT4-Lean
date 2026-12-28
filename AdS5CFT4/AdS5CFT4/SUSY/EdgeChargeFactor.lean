import AdS5CFT4.SUSY.EdgeChargeBarnes

/-! # The entire p=n+2 supergravity column, without a bootstrap input
Gamma recurrences give an explicit true integrated SG/contact ratio at
all twists. The spinless mixed unitarity product then reproduces the
highest allowed p column of the previously external formula (47) from
the original rational 22pp tree, the R⁴ tree, and the free GFF Gram. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.ChargeEdge
open StringTowers TwistFour OneLoopLC PositiveBlock Hahn

def edgeRatio (r:ℝ):=(2*r+7)/(k5 r*(r+3)^2)
def R0 (x:ℝ):=Gamma (x+2)^4/Gamma (2*x+4)
def R1 (x:ℝ):=Gamma (x+2)*Gamma x*Gamma (x+1)^2/Gamma (2*x+2)

theorem columns (r:ℝ):four 2 (r+2) 1 (r+1)=R1 (r+2) ∧
    four 2 (r+2) 2 (r+2)=R0 (r+2):=by
  unfold four R0 R1;constructor <;>ring_nf

theorem beta_ratio {x:ℝ}(X:0<x):
    R1 x=(2*(2*x+3)/((x+1)^2*x))*R0 x:=by
  have g:Gamma (x+1)=x*Gamma x:=Gamma_add_one X.ne'
  have h:Gamma (x+2)=(x+1)*Gamma (x+1):=by
    rw [show x+2=(x+1)+1 by ring,Gamma_add_one (by positivity)]
  have l:Gamma (2*x+4)=(2*x+3)*((2*x+2)*Gamma (2*x+2)):=by
    rw [show 2*x+4=(2*x+3)+1 by ring,Gamma_add_one (by positivity),
      show 2*x+3=(2*x+2)+1 by ring,Gamma_add_one (by positivity)]
  unfold R0 R1;rw [h,l,g];field_simp [(Gamma_pos_of_pos X).ne',
    (Gamma_pos_of_pos (show 0<2*x+2 by positivity)).ne'] <;>ring

theorem integrals_ratio (r:ℕ):exchange r=(edgeRatio r:ℂ)*contact r ∧ contact r≠0:=by
  rw [(integrals r).1,(integrals r).2,(columns r).1,(columns r).2,beta_ratio (show 0<(r:ℝ)+2 by positivity)]
  constructor
  · have H:numer r/(8*((r:ℝ)+1))*(2*(2*((r:ℝ)+2)+3)/(((r:ℝ)+2+1)^2*((r:ℝ)+2)))=edgeRatio r*vertex r:=by
      unfold numer vertex edgeRatio k5 κ;field_simp [(fp r).ne'] <;>ring
    have D:=congrArg Complex.ofReal H
    push_cast at D ⊢
    linear_combination (R0 ((r:ℝ)+2):ℂ)*D
  · apply mul_ne_zero
    · apply Complex.ofReal_ne_zero.mpr;unfold vertex κ fac;positivity
    · apply Complex.ofReal_ne_zero.mpr;unfold R0;exact (div_pos (pow_pos (Gamma_pos_of_pos (by positivity)) _)
        (Gamma_pos_of_pos (by positivity))).ne'

/-- For arbitrary r the product really has no double pole on shell j<r;
both negative-Gamma s poles first occur at j=r. The sign convention is
s=4+2j−2h, so the two factors have the same orientation. -/
def outer (r j:ℕ)(h:ℂ):=h^2*Complex.Gamma (h-j)*Complex.Gamma (h+((r:ℂ)-j))

theorem no_lower {r j:ℕ}(J:j<r):Tendsto (outer r j) hole (𝓝 0):=by
  have I:Tendsto (fun h:ℂ↦h) hole (𝓝 0):=nhdsWithin_le_nhds
  have P:0<((r:ℂ)-j).re:=by simp;exact_mod_cast J
  have T:Tendsto (fun h:ℂ↦h+((r:ℂ)-j)) hole (𝓝 ((r:ℂ)-j)):=by simpa using I.add_const ((r:ℂ)-j)
  have E:=((I.mul (signed_gamma j)).mul ((gamma_diff P).continuousAt.tendsto.comp T))
  simp only [zero_add,zero_mul] at E
  apply E.congr';filter_upwards with h
  change h*(h*Complex.Gamma (h-j))*Complex.Gamma (h+((r:ℂ)-j))=
    h^2*Complex.Gamma (h-j)*Complex.Gamma (h+((r:ℂ)-j))
  ring

theorem first_outer (r:ℕ):Tendsto (outer r r) hole (𝓝 ((-1:ℂ)^r/(r.factorial:ℂ))):=by
  have H:=(signed_gamma r).mul (signed_gamma 0);simp only [CharP.cast_eq_zero,sub_zero,pow_zero,
    Nat.factorial_zero,Nat.cast_one,div_one,mul_one] at H
  apply H.congr';filter_upwards with h;unfold outer;simp;ring

theorem scalar_read (r:ℕ)(weights:ℕ→ℝ):
    (∑'l:ℕ,weights l*(0:ℝ)^l*series (r+l+4:ℝ) 0)=weights 0:=by
  rw [tsum_eq_single 0 (fun i h↦by simp [zero_pow h])]
  simp only [pow_zero,mul_one,Nat.cast_zero,add_zero];unfold series
  rw [tsum_eq_single 0 (fun i h↦by simp [zero_pow h])];simp [coeff]

/-- Two orderings for SG–R⁴, only one for R⁴–R⁴. -/
theorem edge_interference (r:ℕ):
    2*(exchange r/contact r)*(observed r r:ℂ)=(single r (r+2):ℂ):=by
  have E:=integrals_ratio r
  rw [E.1,mul_div_cancel_right₀ _ E.2,taken_square (le_refl r)]
  exact_mod_cast (show 2*edgeRatio (r:ℝ)*StringTowers.square r (r+2)=single r (r+2) by
    unfold edgeRatio StringTowers.square single κ k5 k3;field_simp;ring)

#print axioms no_lower
#print axioms first_outer
#print axioms edge_interference
end AdS5CFT4.SUSY.ChargeEdge
