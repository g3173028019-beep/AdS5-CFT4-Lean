import AdS5CFT4.SUSY.GaugeScalarMixedTrace
/-! Ordered actual two-annihilator coefficient reads of
the two physical quadratic traces. The reversed fermion
pair has the opposite ordinary exterior contraction; the
raw angular convention contributes exactly the compensating
sign. No use of planar spin density to infer these colors. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.GaugeScalarMixed
open SL2Finite (Poly Coord Ix)
open SL21Finite (Ext)
set_option backward.isDefEq.respectTransparency false
lemma read_gFZ{N:ℕ}(p q:Ix N):readB (0,p) (1,q) (gaugeScalar N)=metric p q:=by
 simp only [gaugeScalar,tracePair,readB_finSum,readB_scale,rawPair,ite_true,readB_even]
 simp [δm,Prod.mk.injEq,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
lemma read_gZF{N:ℕ}(p q:Ix N):readB (1,p) (0,q) (gaugeScalar N)=metric p q:=by
 simp only [gaugeScalar,tracePair,readB_finSum,readB_scale,rawPair,ite_true,readB_even]
 simp [δm,Prod.mk.injEq,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq',metric_sym]
lemma read_gOdd{N:ℕ}(p q:Coord 2 N):readO p q (gaugeScalar N)=0:=by
 simp [gaugeScalar,tracePair,readO_finSum,readO_scale,rawPair,readO_even]
lemma read_fUV{N:ℕ}(p q:Ix N):readO (0,p) (1,q) (fermPair N)=metric p q:=by
 simp only [fermPair,tracePair,readO_finSum,readO_scale,rawPair,Bool.false_eq_true,ite_false,ite_true,readO_odd]
 simp [δm,Prod.mk.injEq,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
lemma read_fVU{N:ℕ}(p q:Ix N):readO (1,p) (0,q) (fermPair N)= -metric p q:=by
 simp only [fermPair,tracePair,readO_finSum,readO_scale,rawPair,Bool.false_eq_true,ite_false,ite_true,readO_odd]
 simp [δm,Prod.mk.injEq,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq',metric_sym,
    mul_neg,Finset.sum_neg_distrib]
lemma read_fEven{N:ℕ}(p q:Coord 2 N):readB p q (fermPair N)=0:=by
 simp [fermPair,tracePair,readB_finSum,readB_scale,rawPair,readB_odd]
def rawRead{N:ℕ}(s t:Bool)(p q:Ix N)(F:Ext N):ℂ:=
 if s then if t then readB (0,p) (1,q) F else -(readO (1,p) (0,q) F)
 else if t then readO (0,p) (1,q) F else readB (1,p) (0,q) F
theorem raw_read_gauge{N:ℕ}(s t:Bool)(p q:Ix N):
 rawRead s t p q (gaugeScalar N)=if s=t then metric p q else 0:=by
 cases s<;>cases t<;>simp [rawRead,read_gFZ,read_gZF,read_gOdd]
theorem raw_read_ferm{N:ℕ}(s t:Bool)(p q:Ix N):
 rawRead s t p q (fermPair N)=if s=t then 0 else metric p q:=by
 cases s<;>cases t<;>simp [rawRead,read_fUV,read_fVU,read_fEven]
lemma rawRead_add{N:ℕ}(s t:Bool)(p q:Ix N)(F G:Ext N):
 rawRead s t p q (F+G)=rawRead s t p q F+rawRead s t p q G:=by
 cases s<;>cases t<;>simp [rawRead,readB_add,readO_add,neg_add,add_comm]
lemma rawRead_scale{N:ℕ}(s t:Bool)(p q:Ix N)(a:ℂ)(F:Ext N):
 rawRead s t p q (a • F)=a*rawRead s t p q F:=by
 cases s<;>cases t<;>simp [rawRead,readB_scale,readO_scale,mul_neg]
#print axioms raw_read_gauge
#print axioms raw_read_ferm
end AdS5CFT4.SUSY.GaugeScalarMixed
