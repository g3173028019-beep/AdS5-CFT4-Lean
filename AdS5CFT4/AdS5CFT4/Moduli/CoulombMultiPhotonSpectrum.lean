import AdS5CFT4.Moduli.CoulombMultiPhotonConnection
/-! General six-component commuting scalar mass changes the orbital
operator only by the actual invariant squared norm. The magnetic
spin term is the identical unit-complex-root operator already used
in the proper-time calculation. -/
noncomputable section
namespace AdS5CFT4.Moduli.MultiPhoton
open Gauge LandauW Finset
open scoped BigOperators

def aligned(M:ℝ):RealSix:=fun I=>if I=0 then M else 0
theorem aligned_mass(M:ℝ):massSq (aligned M)=M^2:=by
  simp [massSq,aligned,ite_pow]
theorem aligned_conn(B M:ℝ)(j:Label):oneConn B (aligned M) j=magConn B M j:=by
  cases j with
  | inl i=>simp [oneConn,magConn]
  | inr I=>by_cases e:I=0 <;>simp [oneConn,aligned,e,magConn,mC,const]
theorem aligned_cov(B M:ℝ)(j:Label)(f:Smooth):
    rootD B (aligned M) j f=scalarCov B M j f:=by
  rw [rootD,scalarCov,aligned_conn]
theorem aligned_field(B M:ℝ)(i j:Label):
    rootF B (aligned M) i j=scalarField B M i j:=by
  simp only [rootF,scalarField,aligned_conn]

theorem rootF_independent(B:ℝ)(d:RealSix)(i j:Label):
    rootF B d i j=rootF B (aligned 0) i j:=by
  cases i <;>cases j <;>simp [rootF,oneConn,baseD,magConn,iC,mC,const,d_constant,continuum.leibniz]

theorem scalar_root_squared(B:ℝ)(d:RealSix)(i:Fin 6)(f:Smooth):
    rootD B d (.inr i) (rootD B d (.inr i) f)=
      const (-(d i:ℂ)^2)*f:=by
  unfold rootD
  simp only [baseD,Sum.elim_inr,AddMonoidHom.zero_apply,zero_add,oneConn]
  calc
    _=iC^2*(mC (d i))^2*f:=by ring
    _=_:=by rw [iSquare];unfold mC const;rw [←map_pow,map_neg];ring

theorem scalar_root_total(B:ℝ)(d:RealSix)(f:Smooth):
    (∑ i:Fin 6,rootD B d (.inr i) (rootD B d (.inr i) f))=
      const (-(massSq d:ℂ))*f:=by
  simp_rw [scalar_root_squared,←sum_mul]
  congr 1
  unfold const massSq
  push_cast
  simp only [Finset.sum_neg_distrib]

theorem mass_shell_reduction(B:ℝ)(d:RealSix)(f:Smooth):
    (∑ i:Label,rootD B d i (rootD B d i f))=
      ∑ i:Label,scalarCov B (Real.sqrt (massSq d)) i
        (scalarCov B (Real.sqrt (massSq d)) i f):=by
  have D:0≤massSq d:=sum_nonneg (fun i _=>sq_nonneg (d i))
  simp only [←aligned_cov,Fintype.sum_sum_type,scalar_root_total,aligned_mass,Real.sq_sqrt D]
  rfl

theorem actual_spin_reduction(B:ℝ)(d:RealSix)(v:Label→Smooth)(j:Label):
    (∑i:Label,(rootD B d i (rootD B d i (v j))-2*rootF B d i j*v i))=
      spinBox B (Real.sqrt (massSq d)) v j:=by
  unfold spinBox
  simp only [sum_sub_distrib,mass_shell_reduction]
  congr 1
  apply sum_congr rfl;intro i _
  rw [←aligned_field,rootF_independent B d i j,
    rootF_independent B (aligned (Real.sqrt (massSq d))) i j]

#print axioms scalar_root_total
#print axioms rootF_independent
#print axioms actual_spin_reduction
end AdS5CFT4.Moduli.MultiPhoton
