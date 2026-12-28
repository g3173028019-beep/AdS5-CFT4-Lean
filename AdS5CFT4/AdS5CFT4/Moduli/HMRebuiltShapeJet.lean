import AdS5CFT4.Moduli.HMEuler
/-! Reconstructed full embedding (five physical coordinates, three
worldvolume axes). The two transverse directions tangent to the
unperturbed sheet and the third normal spatial direction are retained.
Both embedding radius and tangent jets are independently varied. -/
noncomputable section
namespace AdS5CFT4.Moduli.HM
open Real Matrix
abbrev P5:=Fin 5→ℝ
abbrev J5:=Fin 3→P5
def pair5(x:ℝ)(u v:P5):ℝ:=
  -unscaledF x*u 0*v 0+u 0*v 1+u 1*v 0+x^2*(u 2*v 2+u 3*v 3+u 4*v 4)
def base5(V R:ℝ):J5:=![![V,R,0,0,0],![0,0,1,0,0],![0,0,0,1,0]]
def zm(V R:ℝ)(J:J5)(t:ℝ)(i:Fin 3):P5:=fun k=>base5 V R i k+t*J i k
def fullGram(x V R ρ:ℝ)(J:J5)(t:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  fun i j=>pair5 (x+t*ρ) (zm V R J t i) (zm V R J t j)
def entryJet(x V R ρ:ℝ)(J:J5)(i j:Fin 3):ℝ:=
  let u:=base5 V R i;
  let v:=base5 V R j;
  -(2*x+2/x^3)*ρ*u 0*v 0+2*x*ρ*(u 2*v 2+u 3*v 3+u 4*v 4)+
  pair5 x (J i) v+pair5 x u (J j)
theorem full_base(x V R ρ:ℝ)(J:J5):
    fullGram x V R ρ J 0=diagonal ![normF (unscaledF x) V R,x^2,x^2]:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [fullGram,zm,pair5,base5,normF,diagonal_apply] <;>ring
theorem full_entries {x:ℝ}(xp:0<x)(V R ρ:ℝ)(J:J5)(i j:Fin 3):
    HasDerivAt (fun t=>fullGram x V R ρ J t i j) (entryJet x V R ρ J i j) 0:=by
  have rj:HasDerivAt (fun t:ℝ=>x+t*ρ) ρ 0:=by simpa using ((hasDerivAt_id (0:ℝ)).mul_const ρ).const_add x
  have a(k:Fin 3)(l:Fin 5):HasDerivAt (fun t=>zm V R J t k l) (J k l) 0:=by
    simpa [zm] using ((hasDerivAt_id (0:ℝ)).mul_const (J k l)).const_add (base5 V R k l)
  have Fj:HasDerivAt (fun t:ℝ=>unscaledF (x+t*ρ)) ((2*x+2/x^3)*ρ) 0:=by
    unfold unscaledF
    have K:HasDerivAt (fun t:ℝ=>(x+t*ρ)^2) (2*x*ρ) 0:=by simpa only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_mul,add_zero] using rj.fun_pow 2
    have N:((fun t:ℝ=>(x+t*ρ)^2) 0)≠0:=by simpa using pow_ne_zero 2 xp.ne'
    have B:=K.sub ((hasDerivAt_const (0:ℝ) 1).div K N)
    apply B.congr_deriv
    norm_num;field_simp [xp.ne'] <;>ring
  have D1:=((Fj.neg.mul (a i 0)).mul (a j 0))
  have D2:=(a i 0).mul (a j 1)
  have D3:=(a i 1).mul (a j 0)
  have D4:=(rj.pow 2).mul ((((a i 2).mul (a j 2)).add ((a i 3).mul (a j 3))).add ((a i 4).mul (a j 4)))
  have total:=((D1.add D2).add D3).add D4
  apply total.congr_deriv
  simp [entryJet,zm,pair5];ring
def fullArea(x V R ρ:ℝ)(J:J5)(t:ℝ):ℝ:=sqrt (fullGram x V R ρ J t).det
theorem det_jet {x:ℝ}(xp:0<x)(V R ρ:ℝ)(J:J5):
    HasDerivAt (fun t=>(fullGram x V R ρ J t).det)
      (x^4*entryJet x V R ρ J 0 0+normF (unscaledF x) V R*x^2*(entryJet x V R ρ J 1 1+entryJet x V R ρ J 2 2)) 0:=by
  let a:=full_entries xp V R ρ J
  have h:=(((a 0 0).mul (((a 1 1).mul (a 2 2)).sub ((a 1 2).mul (a 2 1)))).sub
    ((a 0 1).mul (((a 1 0).mul (a 2 2)).sub ((a 1 2).mul (a 2 0))))).add
    ((a 0 2).mul (((a 1 0).mul (a 2 1)).sub ((a 1 1).mul (a 2 0))))
  have e:(fun t=>(fullGram x V R ρ J t).det)=fun t=>
    fullGram x V R ρ J t 0 0*(fullGram x V R ρ J t 1 1*fullGram x V R ρ J t 2 2-fullGram x V R ρ J t 1 2*fullGram x V R ρ J t 2 1)-
    fullGram x V R ρ J t 0 1*(fullGram x V R ρ J t 1 0*fullGram x V R ρ J t 2 2-fullGram x V R ρ J t 1 2*fullGram x V R ρ J t 2 0)+
    fullGram x V R ρ J t 0 2*(fullGram x V R ρ J t 1 0*fullGram x V R ρ J t 2 1-fullGram x V R ρ J t 1 1*fullGram x V R ρ J t 2 0):=by
      funext t;rw [det_fin_three];ring
  rw [e];apply h.congr_deriv
  simp [full_base,diagonal_apply];ring
theorem density_jet {x V R:ℝ}(xp:0<x)(q:0<normF (unscaledF x) V R)(ρ:ℝ)(J:J5):
    HasDerivAt (fullArea x V R ρ J)
      (radialForce x V R*ρ+pClock (x^2) (unscaledF x) V R*J 0 0+
      pRadius (x^2) (unscaledF x) V R*J 0 1+
      action (x^2) (unscaledF x) V R*(J 1 2+J 2 3)) 0:=by
  have det0:(fullGram x V R ρ J 0).det=normF (unscaledF x) V R*(x^2)^2:=by
    rw [full_base,det_diagonal];simp [Fin.prod_univ_succ] <;>ring <;>simp
  have dpos:0<(fullGram x V R ρ J 0).det:=by rw [det0];positivity
  unfold fullArea
  apply ((det_jet xp V R ρ J).sqrt dpos.ne').congr_deriv
  rw [det0,sqrt_mul q.le,sqrt_sq (sq_nonneg x),force_d xp q]
  simp [entryJet,base5,pair5,pClock,pRadius,action]
  have nz:(sqrt (normF (unscaledF x) V R))≠0:=(sqrt_pos.mpr q).ne'
  field_simp [xp.ne',nz]
  rw [sq_sqrt q.le] <;> unfold normF <;>ring
#print axioms full_entries
#print axioms density_jet
end AdS5CFT4.Moduli.HM
