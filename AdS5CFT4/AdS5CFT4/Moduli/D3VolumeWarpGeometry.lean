import AdS5CFT4.Moduli.LocalizedSphere8
/-! Ten-dimensional warped product with a flat Lorentzian four-plane,
one domain-wall coordinate, and the actual five-sphere graph.
Three independent logarithmic warps (a,b,c) are kept throughout;
no 5D mass or gauged-supergravity potential is inserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Localized Real
open scoped BigOperators
inductive Ix | r | x (i:Fin 4) | s (i:Fin 5) deriving DecidableEq
open Ix

def sum10(g:Ix→ℝ):ℝ:=g r+∑i:Fin 4,g (x i)+∑i:Fin 5,g (s i)
def eta(i:Fin 4):ℝ:=if i=0 then -1 else 1
theorem eta_sq(i:Fin 4):eta i*eta i=1:=by unfold eta;split_ifs<;>norm_num
def E(a:ℝ):ℝ:=exp (2*a)
theorem Epos(a:ℝ):0<E a:=exp_pos _
def g(a b c:ℝ):Ix→Ix→ℝ
  | r,r=>E b
  | x i,x j=>eta i*δ i j*E a
  | s i,s j=>δ i j*E c
  | _,_=>0
def ginv(a b c:ℝ):Ix→Ix→ℝ
  | r,r=>(E b)⁻¹
  | x i,x j=>eta i*δ i j/E a
  | s i,s j=>δ i j/E c
  | _,_=>0
def gfull(a b c:ℝ)(y:Ang 5):Ix→Ix→ℝ
  | s i,s j=>E c*graphMetric y i j
  | i,j=>g a b c i j
theorem actual_inverse(a b c:ℝ)(i j:Ix):
    sum10 (fun k=>ginv a b c i k*g a b c k j)=if i=j then 1 else 0:=by
  cases i<;>cases j<;>simp [sum10,g,ginv,δ,eta_sq,ite_mul,mul_ite,ite_div,
    Finset.sum_ite_eq,Finset.sum_ite_eq', (Epos a).ne',(Epos b).ne',(Epos c).ne']
  all_goals try split_ifs
  all_goals try simp_all
  all_goals try rw [←mul_assoc,eta_sq,one_mul]
  all_goals field_simp [(Epos a).ne',(Epos b).ne',(Epos c).ne'] <;>try ring
  all_goals simp [pow_two,eta_sq]

theorem gfull_origin(a b c:ℝ)(i j:Ix):gfull a b c 0 i j=g a b c i j:=by
  cases i<;>cases j<;>simp [gfull,g,graphMetric,ysq]<;>ring
theorem gfull_angular_deriv(a b c:ℝ)(k:Fin 5)(i j:Ix):
    HasDerivAt (fun t=>gfull a b c (ypath (0:Ang 5) k t) i j) 0 0:=by
  cases i<;>cases j<;>simp only [gfull]
  all_goals first | exact hasDerivAt_const _ _ | skip
  rename_i i j
  apply ((graphMetric_jet (y:=(0:Ang 5)) (by simp [ysq]) k i j).const_mul (E c)).congr_deriv
  rw [(graph_origin i j k).2,mul_zero]

def gD(a b c da db dc:ℝ):Ix→Ix→ℝ
  | r,r=>2*db*E b
  | x i,x j=>eta i*δ i j*2*da*E a
  | s i,s j=>δ i j*2*dc*E c
  | _,_=>0
theorem E_jet {A:ℝ→ℝ}{u da:ℝ}(d:HasDerivAt A da u):
    HasDerivAt (fun t=>E (A t)) (2*da*E (A u)) u:=by
  unfold E
  apply ((d.const_mul 2).exp).congr_deriv
  ring
theorem g_jet {A B C:ℝ→ℝ}{u da db dc:ℝ}
    (dA:HasDerivAt A da u)(dB:HasDerivAt B db u)(dC:HasDerivAt C dc u)(i j:Ix):
    HasDerivAt (fun t=>g (A t) (B t) (C t) i j) (gD (A u) (B u) (C u) da db dc i j) u:=by
  have a:=E_jet dA
  have b:=E_jet dB
  have c:=E_jet dC
  cases i<;>cases j<;>simp only [g,gD]
  · exact b
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · apply (a.const_mul _).congr_deriv;ring
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · apply (c.const_mul _).congr_deriv;ring

def part(i:Ix)(f:ℝ→ℝ)(u:ℝ):ℝ:=if i=r then deriv f u else 0
def Gamma(a b c da db dc:ℝ):Ix→Ix→Ix→ℝ
  | r,r,r=>db
  | r,x i,x j=> -eta i*δ i j*E a/E b*da
  | r,s i,s j=> -δ i j*E c/E b*dc
  | x i,r,x j|x i,x j,r=>δ i j*da
  | s i,r,s j|s i,s j,r=>δ i j*dc
  | _,_,_=>0
def connection(A B C:ℝ→ℝ)(u:ℝ)(k i j:Ix):ℝ:=
  sum10 (fun p=>ginv (A u) (B u) (C u) k p/2*(
    part i (fun t=>g (A t) (B t) (C t) p j) u+
    part j (fun t=>g (A t) (B t) (C t) p i) u-
    part p (fun t=>g (A t) (B t) (C t) i j) u))
theorem actual_connection {A B C:ℝ→ℝ}{u da db dc:ℝ}
    (dA:HasDerivAt A da u)(dB:HasDerivAt B db u)(dC:HasDerivAt C dc u)(k i j:Ix):
    connection A B C u k i j=Gamma (A u) (B u) (C u) da db dc k i j:=by
  unfold connection part
  have e(i j:Ix):deriv (fun t=>g (A t) (B t) (C t) i j) u=
      gD (A u) (B u) (C u) da db dc i j:=(g_jet dA dB dC i j).deriv
  simp only [e]
  cases k<;>cases i<;>cases j<;>simp [sum10,Gamma,ginv,gD,δ,ite_mul,mul_ite,ite_div,
    Finset.sum_ite_eq,Finset.sum_ite_eq']
  all_goals try split_ifs
  all_goals try simp_all
  all_goals field_simp [(Epos (A u)).ne',(Epos (B u)).ne',(Epos (C u)).ne']
  all_goals simp only [eta]
  all_goals split_ifs <;>ring
#print axioms actual_inverse
#print axioms actual_connection
#print axioms gfull_angular_deriv
end AdS5CFT4.Moduli.VolumeWarp
