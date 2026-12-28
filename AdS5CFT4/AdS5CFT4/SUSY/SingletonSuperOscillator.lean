import AdS5CFT4.SUSY.SingletonOscillators
import AdS5CFT4.SUSY.SingletonCanonicalAlgebra

/-! Actual canonical gl(4|4) super-oscillator convention. The b
sector has U=b, V=−b†, as required by the real-form particle-hole
orientation. All algebraic premises below are supplied by the
genuine Bargmann/exterior operator proofs, not new assumptions. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
abbrev SI:=Canonical.SI
abbrev aIdx:=Canonical.aIdx
abbrev bIdx:=Canonical.bIdx
abbrev cIdx:=Canonical.cIdx
abbrev odd:=Canonical.odd
abbrev signed {A:Type*} [Neg A] (p q:Bool)(x:A):A:=Canonical.signed p q x

def data:Canonical.CanonicalData Op where
 bc:=bCreate
 ba:=bAnnih
 fc:=fCreate
 fa:=fAnnih
 cc:=bos_create_comm
 aa:=bos_annih_comm
 ac:=bos_CCR
 fcc:=ferm_create_anti
 faa:=ferm_annih_anti
 fac:=ferm_CAR
 bfc:=bos_ferm_C_C
 bfa:=bos_ferm_C_A
 bafc:=bos_ferm_A_C
 bafa:=bos_ferm_A_A

def U:SI→Op:=data.up
def V:SI→Op:=data.down
def δ(i j:SI):Op:=Canonical.CanonicalData.delta i j

theorem u_swap(i j:SI):U i*U j=signed (odd i) (odd j) (U j*U i):=
 data.up_swap i j

theorem v_swap(i j:SI):V i*V j=signed (odd i) (odd j) (V j*V i):=
 data.down_swap i j

theorem vu_swap(i j:SI):V i*U j=signed (odd i) (odd j) (U j*V i)+δ i j:=
 data.down_up i j

#print axioms u_swap
#print axioms v_swap
#print axioms vu_swap
end AdS5CFT4.SUSY.Singleton
