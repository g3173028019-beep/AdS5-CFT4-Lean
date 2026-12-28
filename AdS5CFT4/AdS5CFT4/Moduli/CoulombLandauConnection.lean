import AdS5CFT4.Moduli.CoulombLandauSmooth
/-! The actual unit-charge connection in symmetric gauge on
spatial x1,x2, with one constant scalar separation M. For a
Gaussian in all four coordinates, the transverse orbital mode is
an exact lowest Landau eigenfunction and the free directions
carry the genuine derivative cost. -/
noncomputable section
namespace AdS5CFT4.Moduli.LandauW
open Gauge Matrix Complex Finset
open scoped BigOperators

def iC:Smooth:=const Complex.I
def hB(B:ℝ):Smooth:=const ((B/2:ℝ):ℂ)
def eC(ε:ℝ):Smooth:=const (ε:ℂ)
def mC(M:ℝ):Smooth:=const (M:ℂ)
theorem const_neg(z:ℂ):const (-z) = -const z:=by unfold const;rw [map_neg]
theorem const_mul(z w:ℂ):const (z*w)=const z*const w:=by unfold const;rw [map_mul]
theorem iSquare:iC^2= -1:=by unfold iC const;rw [←map_pow,Complex.I_sq,map_neg,map_one]

theorem dbase_mul(j:Label)(f g:Smooth):baseD continuum j (f*g)=baseD continuum j f*g+f*baseD continuum j g:=by
  cases j <;>simp [baseD,continuum.leibniz]
@[simp] theorem dbase_const(j:Label)(z:ℂ):baseD continuum j (const z)=0:=by cases j <;>simp [baseD,const,d_constant]
@[simp] theorem dbase_ic(j:Label):baseD continuum j iC=0:=dbase_const j _
@[simp] theorem dbase_hb(j:Label)(B:ℝ):baseD continuum j (hB B)=0:=dbase_const j _
@[simp] theorem dbase_ec(j:Label)(ε:ℝ):baseD continuum j (eC ε)=0:=dbase_const j _
@[simp] theorem dbase_mc(j:Label)(M:ℝ):baseD continuum j (mC M)=0:=dbase_const j _
@[simp] theorem dbase_coord(j:Label)(i:Space):
    baseD continuum j (coord i)=if j=.inl i then 1 else 0:=by
  cases j with
  | inl μ=>simp only [baseD,Sum.elim_inl,Sum.inl.injEq,coord_deriv];by_cases h:i=μ <;>simp [h,eq_comm]
  | inr I=>simp [baseD]

def magConn(B M:ℝ)(j:Label):Smooth:=
  if j=.inl 1 then iC*hB B*coord 2 else if j=.inl 2 then -(iC*hB B*coord 1) else
  if j=.inr 0 then -(iC*mC M) else 0

def scalarCov(B M:ℝ)(j:Label)(f:Smooth):Smooth:=baseD continuum j f+magConn B M j*f

def scalarField(B M:ℝ)(i j:Label):Smooth:=baseD continuum i (magConn B M j)-baseD continuum j (magConn B M i)

def fieldExpected(B:ℝ)(i j:Label):Smooth:=
    if i=.inl 1∧j=.inl 2 then -(2*iC*hB B) else if i=.inl 2∧j=.inl 1 then 2*iC*hB B else 0
set_option maxHeartbeats 500000 in
theorem actual_scalar_field(B M:ℝ)(i j:Label):scalarField B M i j=fieldExpected B i j:=by
  cases i <;>cases j <;>rename_i i j <;>fin_cases i <;>fin_cases j <;>
    simp [scalarField,magConn,fieldExpected,dbase_mul] <;>ring

def pcoeff(B M ε:ℝ)(j:Label):Smooth:=
    if j=.inl 0 then -(eC ε*coord 0) else
    if j=.inl 1 then -(hB B*coord 1)+iC*hB B*coord 2 else
    if j=.inl 2 then -(hB B*coord 2)-iC*hB B*coord 1 else
    if j=.inl 3 then -(eC ε*coord 3) else if j=.inr 0 then -(iC*mC M) else 0

theorem actual_cov_packet(B M ε:ℝ)(j:Label):
    scalarCov B M j (packet B ε)=pcoeff B M ε j*packet B ε:=by
  cases j <;>rename_i j <;>fin_cases j <;>
    simp [scalarCov,pcoeff,magConn,baseD,actual_packet_deriv,weights,hB,eC,const_neg] <;>ring

theorem scalar_cov_mul(B M:ℝ)(j:Label)(f g:Smooth):
    scalarCov B M j (f*g)=baseD continuum j f*g+f*scalarCov B M j g:=by
  rw [scalarCov,dbase_mul,scalarCov];ring

theorem actual_cov_packet_twice(B M ε:ℝ)(j:Label):
    scalarCov B M j (scalarCov B M j (packet B ε))=
      (baseD continuum j (pcoeff B M ε j)+(pcoeff B M ε j)^2)*packet B ε:=by
  rw [actual_cov_packet,scalar_cov_mul,actual_cov_packet];ring

def orbital(B M ε:ℝ):Smooth:=-(2*hB B)-(mC M)^2-2*eC ε+(eC ε)^2*(coord 0^2+coord 3^2)

theorem true_orbital_coeff(B M ε:ℝ):
    (∑j:Label,(baseD continuum j (pcoeff B M ε j)+(pcoeff B M ε j)^2))=orbital B M ε:=by
  simp [Fintype.sum_sum_type,Fin.sum_univ_succ,pcoeff,dbase_mul,orbital]
  ring_nf
  rw [iSquare]
  ring

theorem actual_packet_orbital(B M ε:ℝ):
    (∑j:Label,scalarCov B M j (scalarCov B M j (packet B ε)))=orbital B M ε*packet B ε:=by
  simp_rw [actual_cov_packet_twice]
  rw [←Finset.sum_mul,true_orbital_coeff]

def polar(j:Label):Smooth:=if j=.inl 1 then 1 else if j=.inl 2 then iC else 0
def vectorPacket(B ε:ℝ)(j:Label):Smooth:=polar j*packet B ε

theorem polar_deriv(i j:Label):baseD continuum i (polar j)=0:=by
  unfold polar;split_ifs <;>cases i <;>simp [baseD,iC,const,d_constant,(continuum.one')]

theorem physical_transverse(B M ε:ℝ):
    (∑j:Label,scalarCov B M j (vectorPacket B ε j))=0:=by
  unfold vectorPacket
  simp_rw [scalar_cov_mul,polar_deriv,zero_mul,zero_add,actual_cov_packet,←mul_assoc,←Finset.sum_mul]
  have h:(∑j:Label,polar j*pcoeff B M ε j)=0:=by
    simp [Fintype.sum_sum_type,Fin.sum_univ_succ,polar,pcoeff]
    ring_nf;rw [iSquare];ring
  rw [h,zero_mul]

/-- Physical Hessian convention is minus this vectorEnd. -/
def spinBox(B M:ℝ)(v:Label→Smooth)(j:Label):Smooth:=
    ∑i,(scalarCov B M i (scalarCov B M i (v j))-2*scalarField B M i j*v i)
def totalCoeff(B M ε:ℝ):Smooth:=orbital B M ε+4*hB B

theorem spin_cross(B M ε:ℝ)(j:Label):
    (∑i:Label, -(2*scalarField B M i j*polar i))=4*hB B*polar j:=by
  simp_rw [actual_scalar_field]
  cases j <;>rename_i j <;>fin_cases j <;>
    simp [Fintype.sum_sum_type,Fin.sum_univ_succ,polar,fieldExpected] <;> ring_nf <;>
      simp [iSquare] <;>ring

theorem actual_spin_packet(B M ε:ℝ)(j:Label):
    spinBox B M (vectorPacket B ε) j=totalCoeff B M ε*vectorPacket B ε j:=by
  unfold spinBox totalCoeff vectorPacket
  have D(i:Label):scalarCov B M i (scalarCov B M i (polar j*packet B ε))=
      polar j*scalarCov B M i (scalarCov B M i (packet B ε)):=by
    rw [scalar_cov_mul,polar_deriv,zero_mul,zero_add,scalar_cov_mul,polar_deriv,zero_mul,zero_add]
  have S(i:Label):-(2*scalarField B M i j*(polar i*packet B ε))=
      -(2*scalarField B M i j*polar i)*packet B ε:=by ring
  simp_rw [D,sub_eq_add_neg,S,Finset.sum_add_distrib]
  rw [←Finset.mul_sum,←Finset.sum_mul,actual_packet_orbital,spin_cross B M ε j]
  ring
#print axioms actual_scalar_field
#print axioms actual_packet_orbital
#print axioms physical_transverse
#print axioms actual_spin_packet
end AdS5CFT4.Moduli.LandauW
