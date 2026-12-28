import AdS5CFT4.Moduli.D3DilatonWZCurrent
import AdS5CFT4.Moduli.D3CoulombDilatonAnomaly
/-! Finite Weyl-path Euler transgression meets the independently
stated KS flat WZ formula. Use only actual divergence identities
for the compensator and a linear spacetime integration functional
with three explicit vanishing total boundary flux premises.
This isolates exactly the integration-by-parts assumption; no
unconditional statement for arbitrary nondecaying fields. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDilaton
open Real
def AD(T:Scalar4):Vec→ℝ:=fun x=>Afield T x*Dfield T x
def BB(T:Scalar4):Vec→ℝ:=Bfield T
def tDH(T:Scalar4):Vec→ℝ:=fun x=>T.field x*((Dfield T x)^2-HessField T x)
def tB(T:Scalar4):Vec→ℝ:=fun x=>T.field x*Bfield T x
def tAD(T:Scalar4):Vec→ℝ:=fun x=>T.field x*Afield T x*Dfield T x
def A2sq(T:Scalar4):Vec→ℝ:=fun x=>(Afield T x)^2

theorem actual_transgression_flat_WZ (T:Scalar4)(J:ThirdJet T)
    (I:(Vec→ℝ)→ₗ[ℝ]ℝ)(Δa:ℝ)
    (stokesW:I (divergence (eulerCurrentW T))=0)
    (stokesVτ:I (divergence (fun x i=>T.field x*eulerCurrentV T x i))=0)
    (stokesWτ:I (divergence (fun x i=>T.field x*eulerCurrentW T x i))=0):
    I (fun x=> -Δa/(16*Real.pi^2)*transgression T x)=I (flatWZ Δa T):=by
  have w:divergence (eulerCurrentW T)=(2:ℝ) • BB T+AD T:=by
    funext x;exact div_W T x
  have v:divergence (fun x i=>T.field x*eulerCurrentV T x i)=AD T-BB T+tDH T:=by
    funext x;exact div_tauV T J x
  have t:divergence (fun x i=>T.field x*eulerCurrentW T x i)=
      A2sq T+(2:ℝ) • tB T+tAD T:=by
    funext x
    rw [div_tauW]
    unfold A2sq tB tAD
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [w,map_add,map_smul,smul_eq_mul] at stokesW
  rw [v,map_add,map_sub] at stokesVτ
  rw [t,map_add,map_add,map_smul,smul_eq_mul] at stokesWτ
  have h:transgression T=(8/3:ℝ) • tDH T-(4:ℝ) • tB T-(2:ℝ) • tAD T:=by
    funext x
    rw [actual_path_integral]
    unfold tDH tB tAD Dfield HessField Bfield Afield
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have e:I (transgression T)= -4*I (AD T)+2*I (A2sq T):=by
    rw [h,map_sub,map_sub,map_smul,map_smul,map_smul]
    simp only [smul_eq_mul]
    linarith only [stokesW,stokesVτ,stokesWτ]
  have k:flatWZ Δa T=(Δa/(16*Real.pi^2)) • ((4:ℝ) • AD T-(2:ℝ) • A2sq T):=by
    funext x;unfold flatWZ AD A2sq Afield Dfield
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  change I ((-Δa/(16*Real.pi^2)) • transgression T)=_
  rw [map_smul,smul_eq_mul,e,k,map_smul,map_sub,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

#print axioms actual_transgression_flat_WZ
end AdS5CFT4.Moduli.CoulombDilaton
