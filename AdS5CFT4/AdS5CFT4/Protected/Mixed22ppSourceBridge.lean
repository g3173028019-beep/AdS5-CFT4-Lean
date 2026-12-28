import AdS5CFT4.Protected.Mixed22ppFullRational
import AdS5CFT4.Protected.Mixed22ppRelativeAction
import AdS5CFT4.Protected.MixedEqualPairRAngular
import AdS5CFT4.Protected.MixedKKAllAngleNormalization
import AdS5CFT4.Protected.MixedScalarPhysicalChart

/-! The rational full-tree coefficient retained from the source
action with the independently measured external scalar response.
All six separate spin/charge diagrams are expressed in the
common *algebraic variables*, without a common integration domain.
The original scalar/vector/tensor inverse/contraction and its
actual real Mellin transform have been checked in their own
strict strips. This module fixes the same absolute normalization
for all of them and for the complete source-reduced quartic action. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedQuartic.SourceBridge
open Real
open RelativeAction
open AdS5CFT4.Protected.Witten.MixedExchange (charge charge_gt)
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22 (spinExternal spin_external)
open AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead (C0)

def scale(A p:ℝ):ℝ:=p*(p-1)/(2*π^2*A*Gamma p)
lemma absolute_scale(N n:ℕ)(hN:0<N):
 scale (Witten.Contact.Four.Unequal.Pair22.Quartic.actionPrefactor N) (charge n:ℝ)=
 4*(charge n:ℝ)*((charge n:ℝ)-1)/(Gamma (charge n:ℝ)*(N:ℝ)^2):=by
 rw [Witten.Contact.Four.Unequal.Pair22.Quartic.actual_prefactor]
 unfold scale
 have H:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 have P:=Gamma_pos_of_pos (lt_trans zero_lt_one (charge_gt n))
 field_simp [H,P.ne',pi_ne_zero] <;>ring

-- The unnormalized Witten transforms in the physical slot chart.
def sScalarBare(p a:ℝ):ℝ:=C0 p/(4*(p-1)*(a-1))
def sVectorBare(p a c d:ℝ):ℝ:= -C0 p*(c-d)/(a-1)
def sTensorBare(p a c d:ℝ):ℝ:=8*p*C0 p/3*((c^2-c*d+d^2)/(a-1)-a)
def tScalarBare(p c:ℝ):ℝ:=C0 p/(4*(p-1)*(c-1))
def tVectorBare(p a c d:ℝ):ℝ:=C0 p*(2-p-p*a+p*d)/(p*(c-1))
def tTensorBare(p a b c d:ℝ):ℝ:=
 -32*p^2*C0 p/((p+1)*(p+2))*(FullRational.numerator p a b d/(c-1)+c/2)

def sScalar(A:ℝ)(n:ℕ)(a sig tau:ℝ):ℝ:=
 S222 A*S2pp A (charge n:ℝ)*spinExternal n*sScalarBare (charge n:ℝ) a*((sig+tau-1/3)/2)
def sVector(A:ℝ)(n:ℕ)(a c d sig tau:ℝ):ℝ:=
 V22 A*Vpp A (charge n:ℝ)*spinExternal n*sVectorBare (charge n:ℝ) a c d*(2*(sig-tau))
def sTensor(A:ℝ)(n:ℕ)(a c d:ℝ):ℝ:=
 (T A)^2/2*spinExternal n*sTensorBare (charge n:ℝ) a c d

def tScalar(A:ℝ)(n:ℕ)(c sig tau:ℝ):ℝ:=
 (S2pp A (charge n:ℝ))^2*spinExternal n*tScalarBare (charge n:ℝ) c*
 ((sig+((charge n:ℝ)-1)*sig*tau-((charge n:ℝ)-1)/((charge n:ℝ)+1)*sig^2)/(charge n:ℝ))
def tVector(A:ℝ)(n:ℕ)(a c d sig tau:ℝ):ℝ:=
 (V2p A (charge n:ℝ))^2*spinExternal n*tVectorBare (charge n:ℝ) a c d*
 ((charge n:ℝ)/((charge n:ℝ)-1)*(sig-sig*tau-((charge n:ℝ)-2)/((charge n:ℝ)+2)*sig^2))
def tTensor(A:ℝ)(n:ℕ)(a b c d sig:ℝ):ℝ:=
 (T A)^2/2*spinExternal n*tTensorBare (charge n:ℝ) a b c d*sig^2
def contact(A:ℝ)(n:ℕ)(c d sig tau:ℝ):ℝ:=
 direct4 A*spinExternal n*C0 (charge n:ℝ)*
 (4*(charge n:ℝ)*(FullRational.L sig tau+FullRational.L tau sig)+
 2*(FullRational.M (charge n:ℝ) sig tau+FullRational.M (charge n:ℝ) tau sig)-
 4*(charge n:ℝ)*(FullRational.L sig tau*c+FullRational.L tau sig*d))

lemma hp(n:ℕ):2≤(charge n:ℝ):=by unfold charge;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
lemma gamma_pos(n:ℕ):0<Gamma (charge n:ℝ):=Gamma_pos_of_pos (by linarith [hp n])

theorem scalar_s_read{A:ℝ}(hA:0<A)(n:ℕ)(a sig tau:ℝ)(ha:a≠1):
 sScalar A n a sig tau=scale A (charge n:ℝ)*FullRational.directScalar a sig tau:=by
 unfold sScalar
 rw [scalar_equal hA,spin_external]
 unfold sScalarBare C0 scale FullRational.directScalar
 field_simp [hA.ne',pi_ne_zero,(gamma_pos n).ne',show (charge n:ℝ)-1≠0 by linarith [hp n],sub_ne_zero.mpr ha] <;>ring

theorem vector_s_read{A:ℝ}(hA:0<A)(n:ℕ)(a c d sig tau:ℝ)(ha:a≠1):
 sVector A n a c d sig tau=scale A (charge n:ℝ)*FullRational.directVector a c d sig tau:=by
 unfold sVector;rw [vector_equal hA,spin_external]
 unfold sVectorBare C0 scale FullRational.directVector
 field_simp [hA.ne',pi_ne_zero,(gamma_pos n).ne',sub_ne_zero.mpr ha] <;>ring

theorem tensor_s_read{A:ℝ}(hA:0<A)(n:ℕ)(a c d:ℝ)(ha:a≠1):
 sTensor A n a c d=scale A (charge n:ℝ)*FullRational.directTensor a c d:=by
 unfold sTensor;rw [tensor_equal_crossed hA,spin_external]
 unfold sTensorBare C0 scale FullRational.directTensor
 field_simp [hA.ne',pi_ne_zero,(gamma_pos n).ne',sub_ne_zero.mpr ha] <;>ring

theorem scalar_t_read{A:ℝ}(hA:0<A)(n:ℕ)(c sig tau:ℝ)(hc:c≠1):
 tScalar A n c sig tau=scale A (charge n:ℝ)*FullRational.mixedScalar (charge n:ℝ) c sig tau:=by
 unfold tScalar;rw [scalar_crossed hA,spin_external]
 unfold tScalarBare C0 scale FullRational.mixedScalar
 field_simp [hA.ne',pi_ne_zero,(gamma_pos n).ne',show (charge n:ℝ)-1≠0 by linarith [hp n],
  show (charge n:ℝ)≠0 by linarith [hp n],show (charge n:ℝ)+1≠0 by linarith [hp n],sub_ne_zero.mpr hc] <;>ring

theorem vector_t_read{A:ℝ}(hA:0<A)(n:ℕ)(a c d sig tau:ℝ)(hc:c≠1):
 tVector A n a c d sig tau=scale A (charge n:ℝ)*FullRational.mixedVector (charge n:ℝ) a c d sig tau:=by
 unfold tVector;rw [vector_crossed hA (hp n),spin_external]
 unfold tVectorBare C0 scale FullRational.mixedVector
 field_simp [hA.ne',pi_ne_zero,(gamma_pos n).ne',show (charge n:ℝ)-1≠0 by linarith [hp n],
  show (charge n:ℝ)≠0 by linarith [hp n],show (charge n:ℝ)+2≠0 by linarith [hp n],sub_ne_zero.mpr hc] <;>ring

theorem tensor_t_read{A:ℝ}(hA:0<A)(n:ℕ)(a b c d sig:ℝ)(hc:c≠1):
 tTensor A n a b c d sig=scale A (charge n:ℝ)*FullRational.mixedTensor (charge n:ℝ) a b c d sig:=by
 unfold tTensor;rw [tensor_equal_crossed hA,spin_external]
 unfold tTensorBare C0 scale FullRational.mixedTensor
 field_simp [hA.ne',pi_ne_zero,(gamma_pos n).ne',show (charge n:ℝ)+1≠0 by linarith [hp n],
  show (charge n:ℝ)+2≠0 by linarith [hp n],sub_ne_zero.mpr hc] <;>ring

theorem contact_read{A:ℝ}(hA:0<A)(n:ℕ)(c d sig tau:ℝ):
 contact A n c d sig tau=scale A (charge n:ℝ)*FullRational.quartic (charge n:ℝ) c d sig tau:=by
 unfold contact
 rw [quartic_direct hA,spin_external,←FullRational.quartic_from_labels _ _ _ _ _ (show (charge n:ℝ)≠0 by linarith [hp n])]
 unfold C0 scale
 field_simp [hA.ne',pi_ne_zero,(gamma_pos n).ne',show (charge n:ℝ)≠0 by linarith [hp n]] <;>ring

def fullSource(A:ℝ)(n:ℕ)(a b c d sig tau:ℝ):ℝ:=
 sScalar A n a sig tau+sVector A n a c d sig tau+sTensor A n a c d+
 tScalar A n c sig tau+tVector A n a c d sig tau+tTensor A n a b c d sig+
 tScalar A n d tau sig+tVector A n a d c tau sig+tTensor A n a b d c tau+
 contact A n c d sig tau

theorem actual_full_source{A:ℝ}(hA:0<A)(n:ℕ)(a b c d sig tau:ℝ)(ha:a≠1)(hc:c≠1)(hd:d≠1):
 fullSource A n a b c d sig tau=scale A (charge n:ℝ)*FullRational.bulk (charge n:ℝ) a b c d sig tau:=by
 unfold fullSource
 rw [scalar_s_read hA n _ _ _ ha,vector_s_read hA n _ _ _ _ _ ha,tensor_s_read hA n _ _ _ ha,
 scalar_t_read hA n _ _ _ hc,vector_t_read hA n _ _ _ _ _ hc,tensor_t_read hA n _ _ _ _ _ hc,
 scalar_t_read hA n _ _ _ hd,vector_t_read hA n _ _ _ _ _ hd,tensor_t_read hA n _ _ _ _ _ hd,contact_read hA]
 unfold FullRational.bulk FullRational.direct FullRational.crossed
 ring
theorem physical_full_RZ{A:ℝ}(hA:0<A)(n:ℕ)(a b c d sig tau:ℝ)
 (hb:b=a+(charge n:ℝ)-2)(hd:d=2-a-c)(ha:a≠1)(hc:c≠1)(hD:d≠1):
 fullSource A n a b c d sig tau=scale A (charge n:ℝ)/2*AdS5CFT4.SUSY.MixedWardMellin.reduced a b c d tau sig:=by
 rw [actual_full_source hA n _ _ _ _ _ _ ha hc hD,
  FullRational.full_tree_RZ _ _ _ _ _ _ _ hb hd
   (show (charge n:ℝ)≠0 by linarith [hp n]) (show (charge n:ℝ)+1≠0 by linarith [hp n])
   (show (charge n:ℝ)+2≠0 by linarith [hp n]) ha hc hD]
 ring
#print axioms actual_full_source
#print axioms physical_full_RZ
end AdS5CFT4.Protected.MixedQuartic.SourceBridge
