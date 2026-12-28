import AdS5CFT4.SUSY.ChargePrimaryMatrix
import AdS5CFT4.SUSY.AllChargeContactRows

/-! # The rational bivariate OPE inputs are actual Mellin angular series
At each real 0≤z<1 and each signed outer double pole s=4+2j the entire
z-series used by the exact primary projector sums to the independently
integrated tree row at V=1−z. This identifies rational data with a
real, convergent physical calculation rather than a table of inputs. -/
open Real Filter
noncomputable section
namespace AdS5CFT4.SUSY.BlockJet
open ChargeEdge ChargeRows StringTowers TwistFour Hahn PositiveBlock

theorem numeric (r:ℕ):((nSG r:ℚ):ℝ)=numer r ∧ ((nR r:ℚ):ℝ)=vertex r:=by
  unfold nSG nR numer vertex κ fac;push_cast;constructor <;>ring

theorem sign (r j:ℕ):((residue r j:ℚ):ℂ)= -C r j:=by
  unfold residue C;push_cast;rw [pow_succ];ring

theorem sg_weight (r j m:ℕ):((sCoef r j m:ℚ):ℝ)=
    ((residue r j:ℚ):ℝ)*(numer r/numer j)*strength j*ChargeEdge.coef j m:=by
  have H:numer j≠0:=by unfold numer fac;positivity
  have T:Gamma ((j:ℝ)+4)=fac (j+3):=by convert gf (j+3) using 2 <;>push_cast <;>ring
  have U:Gamma ((j:ℝ)+2)=fac (j+1):=by convert gf (j+1) using 2 <;>push_cast <;>ring
  have V:mass (j+3+m) (j+3)=fac (j+m+2)*fac (j+2)/fac (2*j+m+5):=by
    unfold mass;rw [←Nat.cast_add,show j+3+m=j+m+2+1 by omega,gf,show j+3=(j+2)+1 by omega,gf,
      show (j+m+2+1)+(j+2+1)=2*j+m+5+1 by omega,gf]
  unfold sCoef;push_cast;rw [(numeric r).1]
  unfold strength ChargeEdge.coef;rw [T,U,V];unfold bin fac
  field_simp [H] <;>ring

theorem r_weight (r j m:ℕ):((cCoef r j m:ℚ):ℝ)=
    ((residue r j:ℚ):ℝ)*weightC r j*coeff ((j:ℝ)+4) m:=by
  have T:Gamma ((j:ℝ)+4)=fac (j+3):=by convert gf (j+3) using 2 <;>push_cast <;>ring
  have U:mass (j+4) (j+4)=fac (j+3)^2/fac (2*j+7):=by
    unfold mass;rw [←Nat.cast_add,show j+4=j+3+1 by omega,gf,show (j+3+1)+(j+3+1)=2*j+7+1 by omega,gf];ring
  unfold cCoef;push_cast;rw [(numeric r).2,actual_gauss];push_cast
  unfold weightC;rw [T,U];unfold fac;ring

theorem original_series (r j:ℕ)(J:r≤j){z:ℝ}(lo:0≤z)(hi:z<1):
    HasSum (fun m↦z^m*((sCoef r j m:ℚ):ℝ)) (-(logRow r j (1-z)).re) ∧
    HasSum (fun m↦z^m*((cCoef r j m:ℚ):ℝ)) (-(C r j*rawC r j (1-z)).re):=by
  have v:0<1-z:=by linarith
  have h:1-z≤1:=by linarith
  have V:1-(1-z)=z:=by ring
  have S:=((euler_sum j lo hi).mul_left (((residue r j:ℚ):ℝ)*(numer r/numer j)*strength j))
  have T:=((real_sum (h:=(j:ℝ)+4) (by positivity) lo hi).mul_left (((residue r j:ℚ):ℝ)*weightC r j))
  have E:C r j= -((((residue r j:ℚ):ℝ):ℂ)):=by push_cast;rw [sign];ring
  rw [(original J v).2,contact_angular r j v h,V,E]
  push_cast
  constructor
  · convert S using 1
    · funext m;rw [sg_weight];ring
    · simp [←Complex.ofReal_mul];ring
  · convert T using 1
    · funext m;rw [r_weight];ring
    · simp [←Complex.ofReal_mul];ring

#print axioms original_series
end AdS5CFT4.SUSY.BlockJet
