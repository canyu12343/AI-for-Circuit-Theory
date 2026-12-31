"""Run cubic_partition.py with the degree limits of catalogue.md."""
from pathlib import Path


def main():
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    root=Path(__file__).resolve().parent
    s=(root/'cubic_partition.py').read_text(encoding='utf-8-sig')
    edits=[
        ("    early='++total.states;'", """    for old,new in [('int D=6,t=', 'int D=8,t='),
                    ('A.width()+base!=6','A.width()+base!=6&&A.width()+base!=8')]:
        assert prog.count(old)==1
        prog=prog.replace(old,new)
    early='++total.states;'""",1),
        ('range(-4,5,2)','range(-6,7,2)',2),
        ('range(-5,6,2)','range(-7,8,2)',1),
        ('width(E,O)<6','width(E,O)<8',2),
        ('[1,3,5]','[1,3,5,7]',1),
        ('range(0,7,2),range(-6,7,2)','range(0,9,2),range(-8,9,2)',1),
        ('range(-12,13,2)','range(-16,17,2)',1),
        ('>6:', '>8:',3),
        ('span(extent(terms))>6', 'span(extent(terms))>8',1),
        ('width(A,B,x)+width(E,O)==6','width(A,B,x)+width(E,O) in (6,8)',1),
        ('[24217,21656,9522,107373],[5935,5627,875,12409]',
         '[112283,76841,24308,264017],[35569,28561,3175,57025]',1)]
    for old,new,count in edits:
        assert s.count(old)==count,(old,s.count(old))
        s=s.replace(old,new)
    scope={'__file__':__file__,'__name__':'alternate_partitions'}
    exec(compile(s,'cubic_partition.py','exec'),scope)
    scope['audit'](root)


if __name__=='__main__':
    main()
