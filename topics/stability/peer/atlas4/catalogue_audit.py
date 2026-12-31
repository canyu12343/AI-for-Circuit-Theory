"""Repeat the independent coefficient audit of height_cross.py on catalogue.md.
Use the same degree loops and the alternate integral Bezout search.
"""
from pathlib import Path

root=Path(__file__).resolve().parent


def main():
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    s=(root/'height_cross.py').read_text(encoding='utf-8-sig')
    s=s.replace('cubic_grid','catalogue_grid').replace('cubic_triple','catalogue_triple')
    old="        src='#define CUBIC\\n'+src"
    patch="""        for old,new in [('int D=6,t=', 'int D=8,t='),
                        ('A.width()+base!=6','A.width()+base!=6&&A.width()+base!=8')]:
            assert src.count(old)==1
            src=src.replace(old,new)
"""
    assert s.count(old)==1
    s=s.replace(old,patch+old)
    scope={'__file__':__file__,'__name__':'alternate_audit'}
    exec(compile(s,'height_cross.py','exec'),scope)
    scope['execute'](['cubic'])


if __name__=='__main__':
    main()
