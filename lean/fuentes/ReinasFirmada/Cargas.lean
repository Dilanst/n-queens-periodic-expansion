import ReinasFirmada.Algebra
import ReinasFirmada.Potencial
namespace ReinasFirmada.Doble
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open ReinasRefina ReinasRefina.Centros
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700


variable {n : ℕ} {P : Perfil} {N : NucleoL}

def fallo (P : Perfil) (N : NucleoL) (hn : 0<n) :=
  am P hn - pasoInv (1/(n:ℝ)) (Hm N hn) *ᵥ vm P N hn

def vuelta (P : Perfil) (N : NucleoL) (hn : 0<n) :=
  pasoInv (1/(n:ℝ)) (Jm N hn) *ᵥ fallo P N hn

def carga (P : Perfil) (N : NucleoL) (z : Linea) := areaHoja P z + potencial P N z

/-- Una misma columna transporta el campo físico y las entradas del resolvente. -/
def columna (N : NucleoL) (hn : 0<n) (i : Etiqueta n hn) (z : Linea) :=
  N.H (lineaFis i) z + (1/(n:ℝ)) * ∑ k : Etiqueta n hn,
    N.J (lineaFis i) (lineaFis k) * N.H (lineaFis k) z

theorem parColumna (N : NucleoL) (hn : 0<n) (i j : Etiqueta n hn) (z : Linea) :
    corrigePar N hn i j z = columna N hn i z * N.J z (lineaFis j) := by
  simp only [corrigePar,parContinuo,columna,add_mul,mul_assoc]
  rw [sum_mul]
  simp only [mul_assoc]

theorem falloEsError (hN : nucleoFisicoJ P N) (hn : 0<n) (i : Etiqueta n hn) :
    EsError hn (fallo P N hn i) (fun z => N.H (lineaFis i) z * carga P N z) := by
  refine ⟨integrableCarga hN _,?_⟩
  simp only [fallo,pasoInv,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec_assoc,
    Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Hm,
    muestraInv,Matrix.of_apply,vm,am,discrepancia,carga]
  rw [ecuacionPotencial hN (lineaFis i)]
  ring

theorem vueltaEsError (hN : nucleoFisicoJ P N) (hn : 0<n) (i : Etiqueta n hn) :
    EsError hn (vuelta P N hn i) (fun z => columna N hn i z * carga P N z) := by
  have hs := errorSuma univ (fun k : Etiqueta n hn =>
    (falloEsError hN hn k).izq (N.J (lineaFis i) (lineaFis k)))
  have ha := (falloEsError hN hn i).mas (hs.izq (1/(n:ℝ)))
  simp only [vuelta,pasoInv,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec_assoc,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [Matrix.mulVec,dotProduct,Jm,muestraInv,
    Matrix.of_apply,columna,add_mul,mul_assoc,sum_mul]
  exact ha

def tabla (hn : 0<n) (J : Matrix (Etiqueta n hn) (Etiqueta n hn) ℝ) : MatV n :=
  ((1/(n:ℝ)) • J).submatrix (lineasHojas hn) (lineasHojas hn)

theorem leeTabla (P : Perfil) (N : NucleoL) (hn : 0<n)
    (J : Matrix (Etiqueta n hn) (Etiqueta n hn) ℝ) (i : LineasD n) :
    (pasoInv (1/(n:ℝ)) J *ᵥ am P hn - vm P N hn) (lineasHojas hn i) =
      respuesta P (tabla hn J) i - potencial P N (lineaFis (lineasHojas hn i)) := by
  simp only [pasoInv,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec_assoc,
    Pi.sub_apply,Pi.add_apply,vm,Pi.smul_apply,smul_eq_mul,add_sub_add_left_eq_sub,
    Matrix.mulVec,dotProduct]
  rw [← Equiv.sum_comp (lineasHojas hn) (fun j => J (lineasHojas hn i) j * am P hn j),
    respuesta,mul_sum]
  simp only [tabla,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,am,
    areaCodigoHoja P hn,mul_assoc]

theorem tablaCorregida (hN : nucleoFisicoJ P N) (hn : 0<n) :
    tabla hn (Jm N hn + ReinasDoble.Inversa.correccion (1/(n:ℝ)) (Hm N hn) (Jm N hn)) =
      muestraJ N.J n + incremento P N.J n := by
  have he : N.H = Hfis P := hN.choose_spec.1
  ext i j
  simp only [tabla,Hm,Jm,muestraJ,ReinasDoble.Inversa.incremento,dif_pos hn,Matrix.add_apply,
    Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,mul_add]
  rw [pesosPerfil,← he]

def centro (P : Perfil) (N : NucleoL) (p : PuntoV n) :=
  ∑ i, potencial P N (ReinasEnergia.caras p.1 p.2 i)

def regresa (P : Perfil) (N : NucleoL) (hn : 0<n) (p : PuntoV n) :=
  ∑ i, vuelta P N hn (lineasHojas hn (caraFisicaV hn p i))

theorem cuatro {g : Fin 4 → ℝ} {L : ℝ} (h : ∀ i, |g i| ≤ L) :
    |∑ i, g i| ≤ 4*L := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans_eq ?_)
  simp

theorem sinCorregir (hN : nucleoFisicoJ P N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (_hn : 0<n) (p : PuntoV n),
      |ReinasMetas.Malla.accion (muestraJ N.J n) (areas P) p - centro P N p| ≤ C/n := by
  obtain ⟨C,hc,h⟩ := aproximaCarga hN
  refine ⟨4*C,by positivity,?_⟩
  intro n hn p
  rw [show ReinasMetas.Malla.accion (muestraJ N.J n) (areas P) p =
    ∑ i, respuesta P (muestraJ N.J n) (caraFisicaV hn p i) from
    sumaCarasV hn p (respuesta P (muestraJ N.J n)),centro,← sum_sub_distrib]
  exact (cuatro (h hn p)).trans_eq (by ring)

theorem conCorreccion (hN : nucleoFisicoJ P N) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ {n : ℕ} (hn : 0<n) (p : PuntoV n),
      |ReinasMetas.Malla.accion (muestraJ N.J n) (areas P) p +
       ReinasMetas.Malla.accion (incremento P N.J n) (areas P) p -
       centro P N p - regresa P N hn p| ≤ W/(n:ℝ)^2 := by
  obtain ⟨M,C,_,hc,hm⟩ := cotasMalla hN
  obtain ⟨L,hl,he⟩ := bruto hN
  refine ⟨4*(6*C*L),by positivity,?_⟩
  intro n hn p
  have hs (X : MatV n) : ReinasMetas.Malla.accion X (areas P) p =
      ∑ i, respuesta P X (caraFisicaV hn p i) := sumaCarasV hn p (respuesta P X)
  rw [hs,hs,centro,regresa,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine (cuatro (L:=(6*C*L)*(1/(n:ℝ))^2) ?_).trans_eq (by ring)
  intro i
  have e := productoDeErrores (am P hn) (vm P N hn) (hm hn) hl (he hn)
    (lineasHojas hn (caraFisicaV hn p i))
  rw [Pi.sub_apply,leeTabla,tablaCorregida hN,fotoCeldaV] at e
  simpa only [respuesta,Matrix.add_apply,add_mul,sum_add_distrib,regresa,vuelta,fallo] using e

end
end ReinasFirmada.Doble
