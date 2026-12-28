import AdS5CFT4.Gauge.FluidHorizonJets
/-! Original first-gradient fluid/gravity EF metric at the local
rest point (unit AdS radius L=1):
-2uμ dxμ(dr+r Aν dxν)+r²(Pμν−f uμuν)dxμdxν+
K(r,T) σμν dxμdxν, with Weyl connection
Aμ = u·∂uμ−(∂·u)uμ/3. The supplied first-order metric ansatz and
regular radial shear profile are physical inputs; we derive its
actual horizon-graph tangent metric and kernel. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidHorizon
open Real
open scoped BigOperators
def delta(i j:Sp):ℝ:=if i=j then 1 else 0
def shear(M:Ax→Sp→ℝ)(i j:Sp):ℝ:=(M i.succ j+M j.succ i)/2-expansion M/3*delta i j
def restLower(i:Ax):ℝ:=eta i*rest i
def restProjector(i j:Ax):ℝ:=flat i j+restLower i*restLower j
def restShear(M:Ax→Sp→ℝ)(i j:Ax):ℝ:=Fin.cases 0 (fun k=>Fin.cases 0 (shear M k) j) i
def connection(M:Ax→Sp→ℝ)(i:Ax):ℝ:=Fin.cases (expansion M/3) (acc M) i
def graphMetric(H K ε:ℝ)(B:Ax→ℝ)(M:Ax→Sp→ℝ)(i j:Ax):ℝ:=
    H^2*restProjector i j-
      restLower i*(ε*H*B j+ε*H*connection M j)-
      restLower j*(ε*H*B i+ε*H*connection M i)+ε*K*restShear M i j
theorem actual_shear_trace(M:Ax→Sp→ℝ):∑i:Sp,shear M i i=0:=by
  unfold shear expansion delta
  norm_num [Fin.sum_univ_succ]
  ring
theorem actual_shear_sym(M:Ax→Sp→ℝ)(i j:Sp):shear M i j=shear M j i:=by
  have E:delta i j=delta j i:=by simp [delta,eq_comm]
  unfold shear
  rw [E]
  ring
theorem actual_Weyl_connection(M:Ax→Sp→ℝ)(i:Ax):
    connection M i=eta i*bgrad M 0 i-expansion M/3*restLower i:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · norm_num [connection,restLower,eta,rest,bgrad]
  · fin_cases j <;>norm_num [connection,restLower,eta,rest,bgrad,acc] <;>rfl
theorem actual_graph_kernel {H A K ε:ℝ}(hp:0<H)(ap:0<A)(B:Ax→ℝ)(M:Ax→Sp→ℝ)
    (E:∀j:Ax,stressDiv H A B M j=0):
    (∀j:Ax,graphMetric H K ε B M 0 j=0)∧
    (∀i j:Sp,graphMetric H K ε B M i.succ j.succ=H^2*delta i j+ε*K*shear M i j):=by
  obtain ⟨B0,Bi⟩:=(ideal_constraints hp ap B M).mp E
  have Z:∀i:Ax,B i+connection M i=0:=by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [connection,B0];ring
    · simp [connection,Bi]
  have C:∀i:Ax,ε*H*B i+ε*H*connection M i=0:=by intro i;rw [←mul_add,Z,mul_zero]
  unfold graphMetric
  simp_rw [C,mul_zero,sub_zero]
  constructor
  · intro j
    refine Fin.cases ?_ (fun k=>?_) j
    · norm_num [restProjector,restLower,rest,flat,eta,restShear]
    · fin_cases k <;>norm_num [restProjector,restLower,rest,flat,eta,restShear]
  · intro i j
    rw [show restShear M i.succ j.succ=shear M i j by simp [restShear]]
    fin_cases i <;>fin_cases j <;>
      norm_num [restProjector,restLower,rest,flat,eta,delta]
theorem nonzero_spatial_metric {H K ε:ℝ}(hp:0<H)(M:Ax→Sp→ℝ)
    (small:∀i j:Sp,|ε*K*shear M i j|<H^2/4):
    ∀v:Sp→ℝ,(∃i,v i≠0)→
      0<∑i:Sp,∑j:Sp,(H^2*delta i j+ε*K*shear M i j)*v i*v j:=by
  intro v hv
  let Q:=∑i:Sp,(v i)^2
  have P:0<Q:=by
    obtain ⟨i,I⟩:=hv
    exact Finset.sum_pos' (fun j _=>sq_nonneg (v j)) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero I⟩
  have B(i j:Sp):-(H^2/8)*(v i^2+v j^2) ≤ (ε*K*shear M i j)*v i*v j:=by
    have A:=le_of_lt (small i j)
    have C:|v i*v j|≤(v i^2+v j^2)/2:=by
      rw [abs_mul]
      nlinarith [sq_abs (v i),sq_abs (v j),sq_nonneg (|v i|-|v j|)]
    have D:0≤ |v i*v j|:=abs_nonneg _
    have E:0≤H^2/4:=by positivity
    have F:=mul_le_mul A C D E
    have G:=neg_abs_le (ε*K*shear M i j*(v i*v j))
    rw [abs_mul] at G
    linarith
  have S: ∑i:Sp,∑j:Sp,-(H^2/8)*(v i^2+v j^2)≤∑i:Sp,∑j:Sp,ε*K*shear M i j*v i*v j:=
    Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>B i j))
  have E:(∑i:Sp,∑j:Sp,(H^2*delta i j+ε*K*shear M i j)*v i*v j)=
      H^2*Q+∑i:Sp,∑j:Sp,ε*K*shear M i j*v i*v j:=by
    unfold Q delta
    norm_num [Fin.sum_univ_succ]
    ring
  have C:(∑i:Sp,∑j:Sp,-(H^2/8)*(v i^2+v j^2))=-(3*H^2/4)*Q:=by
    unfold Q;norm_num [Fin.sum_univ_succ];ring
  rw [E]
  rw [C] at S
  have G:0<H^2*Q/4:=by positivity
  linarith
#print axioms actual_graph_kernel
#print axioms nonzero_spatial_metric
end AdS5CFT4.Gauge.FluidHorizon
